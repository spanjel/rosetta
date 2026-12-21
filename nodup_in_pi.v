From Stdlib Require Import List.
From Stdlib Require Import Eqdep_dec.

Section nodup_in_pi.

Local Abbreviation pip P := (forall p1 p2 : P, p1 = p2).
Lemma NoDup_In_proof_irrelevant {A l} :
  (forall a b : A, pip (a = b)) -> NoDup l -> (forall a : A, pip (In a l)).
Proof.
  induction l as [ | a l IHl ]; [ simpl; intros; contradiction | ].
  simpl. intros pieqA ndt a0 in1 in2. inversion ndt; subst.
  destruct in1, in2; subst;
  try contradiction;
  apply f_equal; auto.
Qed.

Lemma NoDup_In_proof_irrelevant2 {A l} :
  (forall a b : A, {a=b}+{a<>b}) -> NoDup l -> (forall a : A, pip (In a l)).
Proof.
  intros eq_A_dec ndl.
  apply NoDup_In_proof_irrelevant; [ | assumption ].
  apply eq_proofs_unicity. intros. destruct (eq_A_dec x y); auto.
Qed.
End nodup_in_pi.
