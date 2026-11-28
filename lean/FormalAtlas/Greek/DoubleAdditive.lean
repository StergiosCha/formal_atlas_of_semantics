import FormalAtlas.Semantics

/-!
Chatzikyriakidis and Spathas, AMGL36 (2015), slides 6, 14 and 18–19.
The Atlas supplies worlds, contextual candidate sets and the observation
`Meaning.definedTrue`. The Rocq counterpart is
`research/greek-double-ke/DoubleAdditive.v`.
-/
namespace FormalAtlas.Greek.DoubleAdditive

universe u v

variable {Entity : Type u} {World : Type v}

def antecedent (p : Entity → Intension World) (c : Entity → Prop) (x : Entity)
    (w : World) : Prop :=
  ∃ y, c y ∧ y ≠ x ∧ p y w

def originalAdditive (p : Entity → Intension World) (c : Entity → Prop)
    (x : Entity) : Meaning World :=
  ⟨antecedent p c x, p x⟩

def revisedAdditive (p : Entity → Intension World) (c : Entity → Prop)
    (x : Entity) : Meaning World :=
  ⟨antecedent p c x, fun w => p x w ∧ antecedent p c x w⟩

def doubleAdditive (p : Entity → Intension World) (cx cy : Entity → Prop)
    (x y : Entity) : Meaning World :=
  let left := revisedAdditive p cx x
  let right := revisedAdditive p cy y
  ⟨fun w => left.presupposition w ∧ right.presupposition w,
   fun w => left.assertion w ∧ right.assertion w⟩

variable (p : Entity → Intension World) (cx cy : Entity → Prop) (x y : Entity) (w : World)

theorem original_revised_on_defined_truth :
    (originalAdditive p cx x).definedTrue w ↔ (revisedAdditive p cx x).definedTrue w :=
  ⟨fun ⟨other, px⟩ => ⟨other, px, other⟩, fun ⟨other, px, _⟩ => ⟨other, px⟩⟩

theorem double_entails_distribution (h : (doubleAdditive p cx cy x y).definedTrue w) :
    distributesOver p [x, y] w := by
  intro z member
  cases member with
  | head => exact h.2.1.1
  | tail _ rest =>
    cases rest with
    | head => exact h.2.2.1
    | tail _ empty => cases empty

theorem mutual_antecedents (distinct : x ≠ y) (allowY : cx y) (allowX : cy x) :
    distributesOver p [x, y] w ↔ (doubleAdditive p cx cy x y).definedTrue w := by
  constructor
  · intro dist
    have px := dist x (.head _)
    have py := dist y (.tail _ (.head _))
    have otherX : antecedent p cx x w := ⟨y, allowY, Ne.symm distinct, py⟩
    have otherY : antecedent p cy y w := ⟨x, allowX, distinct, px⟩
    exact ⟨⟨otherX, otherY⟩, ⟨px, otherX⟩, ⟨py, otherY⟩⟩
  · exact double_entails_distribution p cx cy x y w

theorem unrestricted_nominals (distinct : x ≠ y) :
    distributesOver p [x, y] w ↔
      (doubleAdditive p (fun _ => True) (fun _ => True) x y).definedTrue w :=
  mutual_antecedents p _ _ x y w distinct True.intro True.intro

/-- The focus paper's proposition alternatives (p. 168, (5b)), restricted to
    the image of the candidate individuals under this predicate. -/
def generatedAlternative (p : Entity → Intension World) (c : Entity → Prop)
    (q : Intension World) : Prop := ∃ y, c y ∧ q = p y

theorem individual_proposition_witness (keep : ∀ y, cx y → y ≠ x → p y ≠ p x) :
    antecedent p cx x w ↔
      ∃ q, generatedAlternative p cx q ∧ q ≠ p x ∧ q w := by
  constructor
  · intro ⟨y, candidate, different, holds⟩
    exact ⟨p y, ⟨y, candidate, rfl⟩, keep y candidate different, holds⟩
  · intro ⟨_, ⟨y, candidate, rfl⟩, different, holds⟩
    exact ⟨y, candidate, fun eq => different (congrArg p eq), holds⟩

namespace Models

def praised (x : Bool) (_ : Unit) : Prop := x = true ∨ x = false

private theorem praised_all (x : Bool) : praised x () := by
  cases x with
  | false => exact Or.inr rfl
  | true => exact Or.inl rfl

theorem double_additive_with_mutual_witnesses :
    (doubleAdditive praised (fun _ => True) (fun _ => True) true false).definedTrue () :=
  (unrestricted_nominals praised true false () (by decide)).mp (fun z _ => praised_all z)

theorem restricted_context_blocks_converse :
    distributesOver praised [true, false] () ∧
      ¬ (doubleAdditive praised (fun _ => False) (fun _ => True) true false).definedTrue () := by
  refine ⟨fun z _ => praised_all z, ?_⟩
  intro h
  obtain ⟨_, impossible, _⟩ := h.1.1
  exact impossible

theorem coincident_associates_do_not_supply_each_other :
    distributesOver (fun (_ : Unit) (_ : Unit) => True) [(), ()] () ∧
      ¬ (doubleAdditive (fun _ _ => True) (fun _ => True) (fun _ => True) () ()).definedTrue () := by
  refine ⟨fun _ _ => True.intro, ?_⟩
  intro h
  obtain ⟨⟨⟩, _, different, _⟩ := h.1.1
  exact different rfl

theorem individual_distinctness_is_not_proposition_distinctness :
    let p := fun (_ : Bool) (_ : Unit) => True
    let c := fun (_ : Bool) => True
    antecedent p c true () ∧ ¬ ∃ q, generatedAlternative p c q ∧ q ≠ p true ∧ q () := by
  refine ⟨⟨false, True.intro, by decide, True.intro⟩, ?_⟩
  intro ⟨_, ⟨_, _, rfl⟩, different, _⟩
  exact different rfl

end Models
end FormalAtlas.Greek.DoubleAdditive
