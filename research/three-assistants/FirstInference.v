Theorem eleni_left (Entity : Type)
    (Student Left : Entity -> Prop) (eleni : Entity)
    (every : forall x, Student x -> Left x)
    (student : Student eleni) : Left eleni.
Proof.
  exact (every eleni student).
Qed.
