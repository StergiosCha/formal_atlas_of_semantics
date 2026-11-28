namespace FormalAtlas

theorem eleni_left {Entity : Type}
    (Student Left : Entity → Prop) (eleni : Entity)
    (every : ∀ x, Student x → Left x)
    (student : Student eleni) : Left eleni := by
  exact every eleni student

end FormalAtlas
