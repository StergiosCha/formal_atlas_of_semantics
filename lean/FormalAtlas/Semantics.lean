/-! World-indexed meanings shared by the Atlas studies.
The first instance follows `research/greek-double-ke/DoubleAdditive.v`. -/
namespace FormalAtlas

universe u v

abbrev Intension (World : Type u) := World → Prop

structure Meaning (World : Type u) where
  presupposition : Intension World
  assertion : Intension World

def Meaning.definedTrue {World : Type u} (m : Meaning World) (w : World) : Prop :=
  m.presupposition w ∧ m.assertion w

/-- Each listed individual satisfies the predicate at the evaluation world. -/
def distributesOver {Entity : Type u} {World : Type v}
    (p : Entity → Intension World) (individuals : List Entity) (w : World) : Prop :=
  ∀ x, x ∈ individuals → p x w

end FormalAtlas
