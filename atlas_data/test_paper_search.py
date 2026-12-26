"""Explicit study-to-source identity preserves citations and avoids duplicate works."""
import unittest
from pathlib import Path
from unittest.mock import patch
from paper_search import build_paper_index


class StudyWorkMatches(unittest.TestCase):
    def data(self, studies):
        return {'files': [], 'proof_sources': {}, 'research': {'packages': []},
                'papers': [{'id': 19, 'citation': 'Champollion, L. (2017) - "Parts of a Whole"',
                            'title': 'Parts of a Whole', 'authors': 'Champollion, L.',
                            'year': 2017, 'topic': 'Distributivity'}],
                'extension_studies': studies}

    def index(self, studies):
        with patch('paper_search.comparison_citations', return_value=[]):
            return build_paper_index(self.data(studies), Path('.'))

    def test_explicit_match_preserves_source_and_adds_alias_and_links(self):
        display = 'Lucas Champollion (2017), Parts of a Whole'
        canonical = 'Champollion, L. (2017) - "Parts of a Whole"'
        studies = [{'id': 'stratified-reference', 'title': 'Stratified reference',
                    'works': [display], 'work_matches': {display: canonical}},
                   {'id': 'another', 'title': 'Another study', 'works': [display]}]
        works = [w for w in self.index(studies) if 'Champollion' in w['citation']]
        self.assertEqual(len(works), 1)
        self.assertEqual(works[0]['citation'], canonical)
        self.assertIn(display, works[0]['aliases'])
        self.assertEqual(len(works[0]['links']), 3)

    def test_source_edition_can_be_explicit_match(self):
        display = 'Groenendijk and Stokhof (1990), Dynamic Montague Grammar'
        canonical = 'Jeroen Groenendijk and Martin Stokhof, Dynamic Montague Grammar'
        data = self.data([{'id': 'dmg', 'title': 'DMG', 'works': [display],
                           'work_matches': {display: canonical}}])
        data['source_editions'] = [{'citation': canonical, 'sha256': 'abc'}]
        with patch('paper_search.comparison_citations', return_value=[]):
            works = build_paper_index(data, Path('.'))
        matches = [w for w in works if 'Dynamic Montague Grammar' in w['citation']]
        self.assertEqual(len(matches), 1)
        self.assertEqual(len(matches[0]['links']), 2)

    def test_missing_explicit_target_is_rejected(self):
        with self.assertRaisesRegex(ValueError, 'Unknown work match'):
            self.index([{'id': 'bad', 'title': 'Bad', 'works': ['display'],
                         'work_matches': {'display': 'nonexistent source'}}])

    def test_distinct_year_and_title_are_not_fuzzily_merged(self):
        works = self.index([{'id': 'article', 'title': 'Article',
                            'works': ['Champollion (2015), Stratified reference']}])
        self.assertEqual(len([w for w in works if 'Champollion' in w['citation']]), 2)


if __name__ == '__main__':
    unittest.main()
