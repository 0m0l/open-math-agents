import OMAStatements.S_mo_208422
import Mathlib.Order.Zorn

namespace Mo208422Proof

open OMA.S_mo_208422

/-! ## Part 1: Commutative Ring, Ideal, Module, and Finite-List Utilities -/

private theorem r_add_zero (R : CommRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_add_right_neg (R : CommRing) (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem r_mul_one (R : CommRing) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_mul_lc (R : CommRing) (a b c : R.carrier) :
    R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]

private theorem r_right_distrib (R : CommRing) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_mul_zero (R : CommRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero) = R.zero := R.add_left_neg _
  have h2 : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    calc R.mul a R.zero = R.mul a (R.add R.zero R.zero) := by rw [R.zero_add]
      _ = R.add (R.mul a R.zero) (R.mul a R.zero) := R.left_distrib a R.zero R.zero
  calc R.mul a R.zero = R.add R.zero (R.mul a R.zero) := (R.zero_add _).symm
    _ = R.add (R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero)) (R.mul a R.zero) := by rw [h1]
    _ = R.add (R.neg (R.mul a R.zero)) (R.add (R.mul a R.zero) (R.mul a R.zero)) := R.add_assoc _ _ _
    _ = R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero) := by rw [← h2]
    _ = R.zero := h1

private theorem r_zero_mul (R : CommRing) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_neg (R : CommRing) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have hsum : R.add (R.mul a (R.neg b)) (R.mul a b) = R.zero := by
    rw [← R.left_distrib, R.add_left_neg, r_mul_zero]
  calc R.mul a (R.neg b) = R.add (R.mul a (R.neg b)) R.zero := (r_add_zero R _).symm
    _ = R.add (R.mul a (R.neg b)) (R.add (R.mul a b) (R.neg (R.mul a b))) := by rw [r_add_right_neg]
    _ = R.add (R.add (R.mul a (R.neg b)) (R.mul a b)) (R.neg (R.mul a b)) := (R.add_assoc _ _ _).symm
    _ = R.add R.zero (R.neg (R.mul a b)) := by rw [hsum]
    _ = R.neg (R.mul a b) := R.zero_add _

private theorem r_neg_mul (R : CommRing) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_eq_of_add_neg_eq_zero (R : CommRing) {a b : R.carrier}
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  calc a = R.add a R.zero := (r_add_zero R a).symm
    _ = R.add a (R.add (R.neg b) b) := by rw [R.add_left_neg]
    _ = R.add (R.add a (R.neg b)) b := (R.add_assoc _ _ _).symm
    _ = R.add R.zero b := by rw [h]
    _ = b := R.zero_add b

private theorem rpow_add (R : CommRing) (x : R.carrier) (m n : Nat) :
    rpow R x (m + n) = R.mul (rpow R x m) (rpow R x n) := by
  induction n with
  | zero => simp [rpow, r_mul_one]
  | succ k ih =>
    show R.mul (rpow R x (m + k)) x = R.mul (rpow R x m) (R.mul (rpow R x k) x)
    rw [ih, R.mul_assoc]

private theorem rpow_mul_distrib (R : CommRing) (x y : R.carrier) (n : Nat) :
    rpow R (R.mul x y) n = R.mul (rpow R x n) (rpow R y n) := by
  induction n with
  | zero => simp [rpow, R.one_mul]
  | succ k ih =>
    show R.mul (rpow R (R.mul x y) k) (R.mul x y) =
         R.mul (R.mul (rpow R x k) x) (R.mul (rpow R y k) y)
    rw [ih, R.mul_assoc, R.mul_assoc (rpow R x k), r_mul_lc R (rpow R y k) x y, ← R.mul_assoc]

private theorem rpow_one (R : CommRing) (x : R.carrier) : rpow R x 1 = x :=
  R.one_mul x

private theorem rpow_one_base (R : CommRing) (n : Nat) : rpow R R.one n = R.one := by
  induction n with
  | zero => rfl
  | succ k ih => show R.mul (rpow R R.one k) R.one = R.one; rw [ih, R.one_mul]

private theorem rpow_not_mem (R : CommRing) (p : PrimeIdeal R) {s : R.carrier}
    (hs : ¬ p.toIdeal.mem s) (n : Nat) : ¬ p.toIdeal.mem (rpow R s n) := by
  induction n with
  | zero => exact p.one_not_mem
  | succ k ih =>
    intro h
    rcases p.mul_mem_or h with h1 | h2
    · exact ih h1
    · exact hs h2

private theorem prime_mul_not_mem (R : CommRing) (p : PrimeIdeal R) {s t : R.carrier}
    (hs : ¬ p.toIdeal.mem s) (ht : ¬ p.toIdeal.mem t) : ¬ p.toIdeal.mem (R.mul s t) := fun h =>
  match p.mul_mem_or h with | Or.inl h1 => hs h1 | Or.inr h2 => ht h2

private theorem hom_map_zero {R S : CommRing} (φ : RingHom R S) : φ.toFun R.zero = S.zero := by
  have h : φ.toFun R.zero = S.add (φ.toFun R.zero) (φ.toFun R.zero) := by
    calc φ.toFun R.zero = φ.toFun (R.add R.zero R.zero) := by rw [R.zero_add]
      _ = S.add (φ.toFun R.zero) (φ.toFun R.zero) := φ.map_add R.zero R.zero
  have h1 := S.add_left_neg (φ.toFun R.zero)
  calc φ.toFun R.zero = S.add S.zero (φ.toFun R.zero) := (S.zero_add _).symm
    _ = S.add (S.add (S.neg (φ.toFun R.zero)) (φ.toFun R.zero)) (φ.toFun R.zero) := by rw [h1]
    _ = S.add (S.neg (φ.toFun R.zero)) (S.add (φ.toFun R.zero) (φ.toFun R.zero)) := S.add_assoc _ _ _
    _ = S.add (S.neg (φ.toFun R.zero)) (φ.toFun R.zero) := by rw [← h]
    _ = S.zero := h1

private theorem hom_map_neg {R S : CommRing} (φ : RingHom R S) (a : R.carrier) :
    φ.toFun (R.neg a) = S.neg (φ.toFun a) := by
  have hsum : S.add (φ.toFun (R.neg a)) (φ.toFun a) = S.zero := by
    rw [← φ.map_add, R.add_left_neg, hom_map_zero]
  calc φ.toFun (R.neg a) = S.add (φ.toFun (R.neg a)) S.zero := (r_add_zero S _).symm
    _ = S.add (φ.toFun (R.neg a)) (S.add (φ.toFun a) (S.neg (φ.toFun a))) := by rw [r_add_right_neg]
    _ = S.add (S.add (φ.toFun (R.neg a)) (φ.toFun a)) (S.neg (φ.toFun a)) := (S.add_assoc _ _ _).symm
    _ = S.add S.zero (S.neg (φ.toFun a)) := by rw [hsum]
    _ = S.neg (φ.toFun a) := S.zero_add _

private theorem hom_map_rpow {R S : CommRing} (φ : RingHom R S) (a : R.carrier) (n : Nat) :
    φ.toFun (rpow R a n) = rpow S (φ.toFun a) n := by
  induction n with
  | zero => exact φ.map_one
  | succ k ih =>
    show φ.toFun (R.mul (rpow R a k) a) = S.mul (rpow S (φ.toFun a) k) (φ.toFun a)
    rw [φ.map_mul, ih]

private theorem hom_map_isUnit {R S : CommRing} (φ : RingHom R S) {a : R.carrier}
    (ha : IsUnit R a) : IsUnit S (φ.toFun a) := by
  rcases ha with ⟨b, hb⟩
  exact ⟨φ.toFun b, by rw [← φ.map_mul, hb, φ.map_one]⟩

private theorem unit_inv_unique (R : CommRing) {a b c : R.carrier}
    (hb : R.mul a b = R.one) (hc : R.mul a c = R.one) : b = c := by
  calc b = R.mul R.one b := (R.one_mul b).symm
    _ = R.mul (R.mul a c) b := by rw [hc]
    _ = R.mul c (R.mul a b) := by rw [R.mul_comm a c, R.mul_assoc]
    _ = R.mul c R.one := by rw [hb]
    _ = c := r_mul_one R c

private theorem unit_mul_cancel (R : CommRing) {u a b : R.carrier}
    (hu : IsUnit R u) (h : R.mul u a = R.mul u b) : a = b := by
  rcases hu with ⟨v, hv⟩
  have h1 : R.mul v (R.mul u a) = R.mul v (R.mul u b) := congrArg (R.mul v) h
  rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm v u, hv, R.one_mul, R.one_mul] at h1
  exact h1

private theorem isUnit_rpow (R : CommRing) {a : R.carrier} (ha : IsUnit R a) (n : Nat) :
    IsUnit R (rpow R a n) := by
  rcases ha with ⟨b, hb⟩
  exact ⟨rpow R b n, by rw [← rpow_mul_distrib, hb, rpow_one_base]⟩

private def listSum (R : CommRing) : List R.carrier → R.carrier
  | [] => R.zero
  | x :: xs => R.add x (listSum R xs)

private theorem listSum_append (R : CommRing) (L₁ L₂ : List R.carrier) :
    listSum R (L₁ ++ L₂) = R.add (listSum R L₁) (listSum R L₂) := by
  induction L₁ with
  | nil => simp [listSum, R.zero_add]
  | cons a t ih => simp [listSum, ih, R.add_assoc]

private theorem listSum_mul_left (R : CommRing) (c : R.carrier) (L : List R.carrier) :
    R.mul c (listSum R L) = listSum R (L.map (R.mul c)) := by
  induction L with
  | nil => exact r_mul_zero R c
  | cons a t ih =>
    show R.mul c (R.add a (listSum R t)) = R.add (R.mul c a) (listSum R (t.map (R.mul c)))
    rw [R.left_distrib, ih]

private theorem hom_map_listSum {R S : CommRing} (φ : RingHom R S) (L : List R.carrier) :
    φ.toFun (listSum R L) = listSum S (L.map φ.toFun) := by
  induction L with
  | nil => exact hom_map_zero φ
  | cons a t ih =>
    show φ.toFun (R.add a (listSum R t)) = S.add (φ.toFun a) (listSum S (t.map φ.toFun))
    rw [φ.map_add, ih]

private theorem ideal_listSum_mem (R : CommRing) (I : Ideal R) (L : List R.carrier)
    (hL : ∀ x ∈ L, I.mem x) : I.mem (listSum R L) := by
  induction L with
  | nil => exact I.zero_mem
  | cons a t ih =>
    exact I.add_mem (hL a (List.Mem.head _)) (ih fun x hx => hL x (List.Mem.tail _ hx))

private theorem localRing_unit_of_listSum_unit (A : LocalRing) (L : List A.toRing.carrier)
    (h : IsUnit A.toRing (listSum A.toRing L)) : ∃ x ∈ L, IsUnit A.toRing x := by
  induction L with
  | nil =>
    rcases h with ⟨y, hy⟩
    dsimp only [listSum] at hy
    rw [r_zero_mul] at hy
    exact False.elim (A.nontrivial hy.symm)
  | cons a t ih =>
    rcases A.isLocal a (listSum A.toRing t) h with ha | ht
    · exact ⟨a, List.Mem.head _, ha⟩
    · rcases ih ht with ⟨x, hx, hxu⟩
      exact ⟨x, List.Mem.tail _ hx, hxu⟩

private theorem list_max_nat {α : Type} (P : α → Nat → Prop) (L : List α)
    (h : ∀ x ∈ L, ∃ n : Nat, P x n) : ∃ M : Nat, ∀ x ∈ L, ∃ n : Nat, n ≤ M ∧ P x n := by
  induction L with
  | nil => exact ⟨0, fun _ hx => nomatch hx⟩
  | cons a t ih =>
    rcases h a (List.Mem.head _) with ⟨na, hna⟩
    rcases ih (fun x hx => h x (List.Mem.tail _ hx)) with ⟨Mt, hMt⟩
    refine ⟨max na Mt, fun x hx => ?_⟩
    cases hx with
    | head => exact ⟨na, Nat.le_max_left _ _, hna⟩
    | tail _ hxt =>
      rcases hMt x hxt with ⟨nx, hle, hnx⟩
      exact ⟨nx, Nat.le_trans hle (Nat.le_max_right _ _), hnx⟩

/-- Ideal generated by a predicate `S : R.carrier → Prop`. -/
private def genIdeal (R : CommRing) (S : R.carrier → Prop) : Ideal R where
  mem a := ∃ L : List (R.carrier × R.carrier),
    (∀ p ∈ L, S p.2) ∧ a = listSum R (L.map fun p => R.mul p.1 p.2)
  zero_mem := ⟨[], (fun _ h => nomatch h), rfl⟩
  add_mem := fun {_ _} ⟨L₁, h₁, ha⟩ ⟨L₂, h₂, hb⟩ =>
    ⟨L₁ ++ L₂, (fun p hp => by
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact h₁ p hp1
      · exact h₂ p hp2),
     by rw [ha, hb, List.map_append, listSum_append]⟩
  mul_mem := fun r {_} ⟨L, hL, ha⟩ =>
    ⟨L.map (fun p => (R.mul r p.1, p.2)),
     (fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact hL q hq),
     by
      rw [ha, listSum_mul_left, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro q _
      exact (R.mul_assoc r q.1 q.2).symm⟩

private theorem genIdeal_subset (R : CommRing) (S : R.carrier → Prop) {a : R.carrier}
    (ha : S a) : (genIdeal R S).mem a :=
  ⟨[(R.one, a)], (fun p hp => by
    cases hp with
    | head => exact ha
    | tail _ h => nomatch h),
   by show a = R.add (R.mul R.one a) R.zero; rw [R.one_mul, r_add_zero]⟩

private theorem genIdeal_le (R : CommRing) (S : R.carrier → Prop) (I : Ideal R)
    (hS : ∀ a, S a → I.mem a) {a : R.carrier} (ha : (genIdeal R S).mem a) : I.mem a := by
  rcases ha with ⟨L, hL, rfl⟩
  apply ideal_listSum_mem
  intro x hx
  rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
  exact I.mul_mem q.1 (hS q.2 (hL q hq))

/-! ## Part 2: Krull's Lemma and the Fundamental Theorem of `Spec R` -/

private theorem krull_lemma (R : CommRing) (I : Ideal R) (g : R.carrier)
    (h : ∀ p : PrimeIdeal R, (∀ a, I.mem a → p.toIdeal.mem a) → p.toIdeal.mem g) :
    ∃ n : Nat, I.mem (rpow R g n) := by
  by_contra hno
  have hno' : ∀ n : Nat, ¬ I.mem (rpow R g n) := fun n hn => hno ⟨n, hn⟩
  let Fam : Set (Set R.carrier) := fun S =>
    ∃ J : Ideal R, (∀ a, a ∈ S ↔ J.mem a) ∧ (∀ a, I.mem a → J.mem a) ∧ ∀ n, ¬ J.mem (rpow R g n)
  have hZorn : ∃ M, Maximal (fun S => S ∈ Fam) M := by
    apply zorn_subset Fam
    intro c hc hchain
    by_cases hne : c.Nonempty
    · let U : Set R.carrier := fun a => ∃ S ∈ c, a ∈ S
      let hJ : Ideal R := {
        mem := fun a => U a
        zero_mem := by
          rcases hne with ⟨S₀, hS₀⟩
          rcases hc hS₀ with ⟨J₀, hJ₀, _, _⟩
          exact ⟨S₀, hS₀, (hJ₀ R.zero).mpr J₀.zero_mem⟩
        add_mem := fun {_ _} ⟨S₁, hS₁, ha⟩ ⟨S₂, hS₂, hb⟩ => by
          rcases hchain.total hS₁ hS₂ with h12 | h21
          · rcases hc hS₂ with ⟨J₂, hJ₂, _, _⟩
            exact ⟨S₂, hS₂, (hJ₂ _).mpr (J₂.add_mem ((hJ₂ _).mp (h12 ha)) ((hJ₂ _).mp hb))⟩
          · rcases hc hS₁ with ⟨J₁, hJ₁, _, _⟩
            exact ⟨S₁, hS₁, (hJ₁ _).mpr (J₁.add_mem ((hJ₁ _).mp ha) ((hJ₁ _).mp (h21 hb)))⟩
        mul_mem := fun r {_} ⟨S₁, hS₁, ha⟩ => by
          rcases hc hS₁ with ⟨J₁, hJ₁, _, _⟩
          exact ⟨S₁, hS₁, (hJ₁ _).mpr (J₁.mul_mem r ((hJ₁ _).mp ha))⟩
      }
      refine ⟨U, ⟨hJ, fun _ => Iff.rfl, fun a ha => ?_, fun n ⟨S₁, hS₁, hn⟩ => ?_⟩,
              fun S hS a ha => ⟨S, hS, ha⟩⟩
      · rcases hne with ⟨S₀, hS₀⟩
        rcases hc hS₀ with ⟨J₀, hJ₀, hIJ₀, _⟩
        exact ⟨S₀, hS₀, (hJ₀ a).mpr (hIJ₀ a ha)⟩
      · rcases hc hS₁ with ⟨J₁, hJ₁, _, hgn⟩
        exact hgn n ((hJ₁ _).mp hn)
    · refine ⟨fun a => I.mem a, ⟨I, fun _ => Iff.rfl, fun _ ha => ha, hno'⟩, fun S hS => ?_⟩
      exact False.elim (hne ⟨S, hS⟩)
  rcases hZorn with ⟨M, ⟨JM, hJM, hIM, hgM⟩, hMax⟩
  let hPrime : PrimeIdeal R := {
    toIdeal := JM
    one_not_mem := hgM 0
    mul_mem_or := fun {a b} hab => by
      by_contra hnot
      have ha : ¬ JM.mem a := fun h1 => hnot (Or.inl h1)
      have hb : ¬ JM.mem b := fun h2 => hnot (Or.inr h2)
      let Ja : Ideal R := {
        mem := fun x => ∃ m c, JM.mem m ∧ x = R.add m (R.mul c a)
        zero_mem := ⟨R.zero, R.zero, JM.zero_mem, by rw [r_zero_mul, R.zero_add]⟩
        add_mem := fun {_ _} ⟨m₁, c₁, hm₁, hx₁⟩ ⟨m₂, c₂, hm₂, hx₂⟩ =>
          ⟨R.add m₁ m₂, R.add c₁ c₂, JM.add_mem hm₁ hm₂, by
            rw [hx₁, hx₂, r_right_distrib, R.add_assoc, R.add_assoc]
            congr 1
            rw [← R.add_assoc (R.mul c₁ a), R.add_comm (R.mul c₁ a) m₂, R.add_assoc]⟩
        mul_mem := fun r {_} ⟨m, c, hm, hx⟩ =>
          ⟨R.mul r m, R.mul r c, JM.mul_mem r hm, by rw [hx, R.left_distrib, R.mul_assoc]⟩
      }
      have hga : ∃ n₁, Ja.mem (rpow R g n₁) := by
        by_contra hnoa
        let JaSet : Set R.carrier := fun x => Ja.mem x
        have hJaFam : JaSet ∈ Fam :=
          ⟨Ja, fun _ => Iff.rfl, fun x hx => ⟨x, R.zero, hIM x hx, by rw [r_zero_mul, r_add_zero]⟩,
           fun n hn => hnoa ⟨n, hn⟩⟩
        have hsub : M ⊆ JaSet := fun x hx =>
          ⟨x, R.zero, (hJM x).mp hx, by rw [r_zero_mul, r_add_zero]⟩
        have hle : JaSet ⊆ M := hMax hJaFam hsub
        have haJa : Ja.mem a := ⟨R.zero, R.one, JM.zero_mem, by rw [R.one_mul, R.zero_add]⟩
        exact ha ((hJM a).mp (hle haJa))
      let Jb : Ideal R := {
        mem := fun x => ∃ m c, JM.mem m ∧ x = R.add m (R.mul c b)
        zero_mem := ⟨R.zero, R.zero, JM.zero_mem, by rw [r_zero_mul, R.zero_add]⟩
        add_mem := fun {_ _} ⟨m₁, c₁, hm₁, hx₁⟩ ⟨m₂, c₂, hm₂, hx₂⟩ =>
          ⟨R.add m₁ m₂, R.add c₁ c₂, JM.add_mem hm₁ hm₂, by
            rw [hx₁, hx₂, r_right_distrib, R.add_assoc, R.add_assoc]
            congr 1
            rw [← R.add_assoc (R.mul c₁ b), R.add_comm (R.mul c₁ b) m₂, R.add_assoc]⟩
        mul_mem := fun r {_} ⟨m, c, hm, hx⟩ =>
          ⟨R.mul r m, R.mul r c, JM.mul_mem r hm, by rw [hx, R.left_distrib, R.mul_assoc]⟩
      }
      have hgb : ∃ n₂, Jb.mem (rpow R g n₂) := by
        by_contra hnob
        let JbSet : Set R.carrier := fun x => Jb.mem x
        have hJbFam : JbSet ∈ Fam :=
          ⟨Jb, fun _ => Iff.rfl, fun x hx => ⟨x, R.zero, hIM x hx, by rw [r_zero_mul, r_add_zero]⟩,
           fun n hn => hnob ⟨n, hn⟩⟩
        have hsub : M ⊆ JbSet := fun x hx =>
          ⟨x, R.zero, (hJM x).mp hx, by rw [r_zero_mul, r_add_zero]⟩
        have hle : JbSet ⊆ M := hMax hJbFam hsub
        have hbJb : Jb.mem b := ⟨R.zero, R.one, JM.zero_mem, by rw [R.one_mul, R.zero_add]⟩
        exact hb ((hJM b).mp (hle hbJb))
      rcases hga with ⟨n₁, m₁, c₁, hm₁, hg₁⟩
      rcases hgb with ⟨n₂, m₂, c₂, hm₂, hg₂⟩
      have hprod : JM.mem (rpow R g (n₁ + n₂)) := by
        rw [rpow_add, hg₁, hg₂, r_right_distrib, R.left_distrib, R.left_distrib]
        refine JM.add_mem (JM.add_mem ?_ ?_) (JM.add_mem ?_ ?_)
        · rw [R.mul_comm]; exact JM.mul_mem m₂ hm₁
        · rw [R.mul_comm]; exact JM.mul_mem (R.mul c₂ b) hm₁
        · exact JM.mul_mem (R.mul c₁ a) hm₂
        · have hrew : R.mul (R.mul c₁ a) (R.mul c₂ b) = R.mul (R.mul c₁ c₂) (R.mul a b) := by
            rw [R.mul_assoc c₁ a, r_mul_lc R a c₂ b, ← R.mul_assoc]
          rw [hrew]
          exact JM.mul_mem (R.mul c₁ c₂) hab
      exact hgM (n₁ + n₂) hprod
  }
  have hg1 : JM.mem (rpow R g 1) := by
    rw [rpow_one]
    exact h hPrime hIM
  exact hgM 1 hg1

/-- If `a / 1 = 0` in `R_p` for every `p ∈ D(g)`, then `g^k * a = 0` for some `k`. -/
private theorem spec_basic_inj (R : CommRing) (g a : R.carrier)
    (h : ∀ p : PrimeIdeal R, ¬ p.toIdeal.mem g →
      locPrimeMk R p a R.one p.one_not_mem = (locAtPrime R p).toRing.zero) :
    ∃ k : Nat, R.mul (rpow R g k) a = R.zero := by
  let Ann : Ideal R := {
    mem := fun u => R.mul u a = R.zero
    zero_mem := r_zero_mul R a
    add_mem := fun {_ _} h1 h2 => by rw [r_right_distrib, h1, h2, R.zero_add]
    mul_mem := fun r {_} hu => by rw [R.mul_assoc, hu, r_mul_zero]
  }
  apply krull_lemma R Ann g
  intro p hp
  by_contra hg
  have hzero := h p hg
  rcases @Quotient.exact _ (locPrimeSetoid R p) _ _ hzero with ⟨u, hu, heq⟩
  rw [R.one_mul, R.one_mul, r_mul_zero] at heq
  exact hu (hp u heq)

/-- Raising a finite sum `listSum R L` to a power `k` stays in the ideal generated by `rpow x (r + 1)`. -/
private theorem rpow_listSum_in_genIdeal_rpow (R : CommRing) (r : Nat) (L : List R.carrier) :
    ∃ N : Nat, (genIdeal R (fun y => ∃ x ∈ L, y = rpow R x (r + 1))).mem
      (rpow R (listSum R L) N) := by
  induction L with
  | nil =>
    exact ⟨1, by show (genIdeal R _).mem (rpow R R.zero 1); rw [rpow_one]; exact (genIdeal R _).zero_mem⟩
  | cons a t ih =>
    rcases ih with ⟨Nt, hNt⟩
    let S := fun y => ∃ x ∈ (a :: t), y = rpow R x (r + 1)
    let St := fun y => ∃ x ∈ t, y = rpow R x (r + 1)
    have hSub : ∀ y, St y → S y := fun y ⟨x, hx, hy⟩ => ⟨x, List.Mem.tail _ hx, hy⟩
    have hNt' : (genIdeal R S).mem (rpow R (listSum R t) Nt) :=
      genIdeal_le R St (genIdeal R S) (fun y hy => genIdeal_subset R S (hSub y hy)) hNt
    have ha' : (genIdeal R S).mem (rpow R a (r + 1)) :=
      genIdeal_subset R S ⟨a, List.Mem.head _, rfl⟩
    -- By induction on m, (a + b)^(m + n) lies in the ideal generated by a^m and b^n
    have hBin : ∀ (x y : R.carrier) (I : Ideal R) (m n : Nat),
        I.mem (rpow R x m) → I.mem (rpow R y n) → I.mem (rpow R (R.add x y) (m + n)) := by
      intro x y I m n
      induction m generalizing I n with
      | zero =>
        intro hx _
        rw [Nat.zero_add]
        have h1 : I.mem R.one := hx
        rw [← r_mul_one R (rpow R (R.add x y) n)]
        exact I.mul_mem _ h1
      | succ m ihm =>
        induction n generalizing I with
        | zero =>
          intro _ hy
          have h1 : I.mem R.one := hy
          rw [← r_mul_one R (rpow R (R.add x y) (m + 1 + 0))]
          exact I.mul_mem _ h1
        | succ n ihn =>
          intro hxm hyn
          have hstep : m + 1 + (n + 1) = (m + 1 + n) + 1 := rfl
          rw [hstep]
          show I.mem (R.mul (rpow R (R.add x y) (m + 1 + n)) (R.add x y))
          rw [R.left_distrib]
          refine I.add_mem ?_ ?_
          · have h1 : I.mem (R.mul (rpow R (R.add x y) (m + (n + 1))) x) := by
              -- Use a smaller ideal J = { z | I.mem (z * x) }
              let J : Ideal R := {
                mem := fun z => I.mem (R.mul z x)
                zero_mem := by rw [r_zero_mul]; exact I.zero_mem
                add_mem := fun {_ _} h1 h2 => by rw [r_right_distrib]; exact I.add_mem h1 h2
                mul_mem := fun c {_} hz => by rw [R.mul_assoc]; exact I.mul_mem c hz
              }
              have hJxm : J.mem (rpow R x m) := hxm
              have hJyn : J.mem (rpow R y (n + 1)) := by
                show I.mem (R.mul (rpow R y (n + 1)) x)
                rw [R.mul_comm]; exact I.mul_mem x hyn
              exact ihm J (n + 1) hJxm hJyn
            have heq : m + 1 + n = m + (n + 1) := by omega
            rw [heq]
            exact h1
          · let J : Ideal R := {
              mem := fun z => I.mem (R.mul z y)
              zero_mem := by rw [r_zero_mul]; exact I.zero_mem
              add_mem := fun {_ _} h1 h2 => by rw [r_right_distrib]; exact I.add_mem h1 h2
              mul_mem := fun c {_} hz => by rw [R.mul_assoc]; exact I.mul_mem c hz
            }
            have hJxm : J.mem (rpow R x (m + 1)) := by
              show I.mem (R.mul (rpow R x (m + 1)) y)
              rw [R.mul_comm]; exact I.mul_mem y hxm
            have hJyn : J.mem (rpow R y n) := hyn
            exact ihn J hJxm hJyn
    exact ⟨(r + 1) + Nt, hBin a (listSum R t) (genIdeal R S) (r + 1) Nt ha' hNt'⟩

/-- Fundamental theorem on basic opens `D(g)` of `Spec R`: every section in `O_{Spec R}(D(g))`
    is globally of the form `a / g^k`. -/
private theorem spec_basic_surj (R : CommRing) (g : R.carrier)
    (hDg : (Spec R).isOpen (fun p => ¬ p.toIdeal.mem g))
    (t : ((Spec R).sec (fun p => ¬ p.toIdeal.mem g) hDg).carrier) :
    ∃ k : Nat, ∃ a : R.carrier, ∀ p (hp : ¬ p.toIdeal.mem g),
      t.1 p hp = locPrimeMk R p a (rpow R g k) (rpow_not_mem R p hp k) := by
  -- Step 1: Collect basic opens D(f) ⊆ D(g) on which t = a / f.
  let Good' (f : R.carrier) : Prop :=
    ∃ (hsub : ∀ q : PrimeIdeal R, ¬ q.toIdeal.mem f → ¬ q.toIdeal.mem g) (a : R.carrier),
      ∀ q (hq : ¬ q.toIdeal.mem f), t.1 q (hsub q hq) = locPrimeMk R q a f hq
  -- Every p ∈ D(g) lies in D(f) for some Good' f.
  have hCov : ∀ p : PrimeIdeal R, ¬ p.toIdeal.mem g → ∃ f, Good' f ∧ ¬ p.toIdeal.mem f := by
    intro p hp
    rcases t.2 p hp with ⟨s, hs, hsub, a, b, htab⟩
    rcases htab p hs with ⟨hb, _⟩
    let f := R.mul s b
    have hsub' : ∀ q : PrimeIdeal R, ¬ q.toIdeal.mem f → ¬ q.toIdeal.mem g := fun q hqf =>
      hsub q (fun hqs => hqf (by show q.toIdeal.mem (R.mul s b); rw [R.mul_comm]; exact q.toIdeal.mul_mem b hqs))
    refine ⟨f, ⟨hsub', R.mul s a, fun q hqf => ?_⟩, prime_mul_not_mem R p hs hb⟩
    have hqs : ¬ q.toIdeal.mem s := fun h => hqf (by show q.toIdeal.mem (R.mul s b); rw [R.mul_comm]; exact q.toIdeal.mul_mem b h)
    rcases htab q hqs with ⟨hqb, hqt⟩
    rw [hqt]
    exact @Quotient.sound _ (locPrimeSetoid R q) _ _ ⟨R.one, q.one_not_mem, by
      show R.mul R.one (R.mul (R.mul s b) a) = R.mul R.one (R.mul b (R.mul s a))
      rw [R.mul_assoc, r_mul_lc R b s a]⟩
  -- Step 2: By Krull's lemma, g^N ∈ genIdeal R Good'.
  have hgIn : ∃ N : Nat, (genIdeal R Good').mem (rpow R g N) := by
    apply krull_lemma R (genIdeal R Good') g
    intro p hp
    by_contra hgp
    rcases hCov p hgp with ⟨f, hGoodf, hfp⟩
    exact hfp (hp f (genIdeal_subset R Good' hGoodf))
  rcases hgIn with ⟨N, L, hLGood, hgSum⟩
  have hSubL : ∀ e ∈ L, ∀ q : PrimeIdeal R, ¬ q.toIdeal.mem e.2 → ¬ q.toIdeal.mem g :=
    fun e he => (Classical.choose (hLGood e he))
  -- For each e ∈ L, pick a_e with t = a_e / e.2 on D(e.2).
  let _ : DecidablePred (fun e => e ∈ L) := Classical.decPred _
  let aOf (e : R.carrier × R.carrier) : R.carrier :=
    if h : e ∈ L then Classical.choose (Classical.choose_spec (hLGood e h)) else R.zero
  have haOf_spec : ∀ e (he : e ∈ L) (q : PrimeIdeal R) (hq : ¬ q.toIdeal.mem e.2),
      t.1 q (hSubL e he q hq) = locPrimeMk R q (aOf e) e.2 hq := by
    intro e he q hq
    simp only [aOf, dif_pos he]
    exact Classical.choose_spec (Classical.choose_spec (hLGood e he)) q hq
  -- Step 3: On every pair e₁, e₂ ∈ L, (e₁.2 * e₂.2)^r * (e₂.2 * a₁ - e₁.2 * a₂) = 0.
  have hPair : ∀ p ∈ L.flatMap (fun e₁ => L.map (fun e₂ => (e₁, e₂))),
      ∃ r : Nat, R.mul (rpow R (R.mul p.1.2 p.2.2) r)
        (R.add (R.mul p.2.2 (aOf p.1)) (R.neg (R.mul p.1.2 (aOf p.2)))) = R.zero := by
    intro pair hpair
    rcases List.mem_flatMap.mp hpair with ⟨e₁, he₁, hmem2⟩
    rcases List.mem_map.mp hmem2 with ⟨e₂, he₂, rfl⟩
    apply spec_basic_inj R (R.mul e₁.2 e₂.2)
    intro q hq
    have hq1 : ¬ q.toIdeal.mem e₁.2 := fun h => hq (by rw [R.mul_comm]; exact q.toIdeal.mul_mem e₂.2 h)
    have hq2 : ¬ q.toIdeal.mem e₂.2 := fun h => hq (q.toIdeal.mul_mem e₁.2 h)
    have hEq1 := haOf_spec e₁ he₁ q hq1
    have hEq2 := haOf_spec e₂ he₂ q hq2
    have hEq12 : locPrimeMk R q (aOf e₁) e₁.2 hq1 = locPrimeMk R q (aOf e₂) e₂.2 hq2 := by
      rw [← hEq1, ← hEq2]
    rcases @Quotient.exact _ (locPrimeSetoid R q) _ _ hEq12 with ⟨u, hu, hmul⟩
    exact @Quotient.sound _ (locPrimeSetoid R q) _ _ ⟨u, hu, by
      show R.mul u (R.mul R.one (R.add (R.mul e₂.2 (aOf e₁)) (R.neg (R.mul e₁.2 (aOf e₂))))) =
           R.mul u (R.mul R.one R.zero)
      rw [R.one_mul, R.one_mul, r_mul_zero, R.left_distrib, r_mul_neg, hmul, r_add_right_neg]⟩
  rcases list_max_nat _ _ hPair with ⟨r, hr⟩
  -- For all e₁, e₂ ∈ L, (e₁.2)^r * (e₂.2)^r * (e₂.2 * a₁ - e₁.2 * a₂) = 0,
  -- i.e. (e₂.2)^(r+1) * ((e₁.2)^r * a₁) = (e₁.2)^(r+1) * ((e₂.2)^r * a₂).
  have hCompat : ∀ e₁ ∈ L, ∀ e₂ ∈ L,
      R.mul (rpow R e₂.2 (r + 1)) (R.mul (rpow R e₁.2 r) (aOf e₁)) =
      R.mul (rpow R e₁.2 (r + 1)) (R.mul (rpow R e₂.2 r) (aOf e₂)) := by
    intro e₁ he₁ e₂ he₂
    have hmem : (e₁, e₂) ∈ L.flatMap (fun x => L.map (fun y => (x, y))) :=
      List.mem_flatMap.mpr ⟨e₁, he₁, List.mem_map.mpr ⟨e₂, he₂, rfl⟩⟩
    rcases hr (e₁, e₂) hmem with ⟨k, hle, hk⟩
    have hzero : R.mul (rpow R (R.mul e₁.2 e₂.2) r)
        (R.add (R.mul e₂.2 (aOf e₁)) (R.neg (R.mul e₁.2 (aOf e₂)))) = R.zero := by
      have hsplit : r = (r - k) + k := by omega
      rw [hsplit, rpow_add, R.mul_assoc, hk, r_mul_zero]
    rw [rpow_mul_distrib, R.left_distrib, r_mul_neg] at hzero
    have heq := r_eq_of_add_neg_eq_zero R hzero
    show R.mul (R.mul (rpow R e₂.2 r) e₂.2) (R.mul (rpow R e₁.2 r) (aOf e₁)) =
         R.mul (R.mul (rpow R e₁.2 r) e₁.2) (R.mul (rpow R e₂.2 r) (aOf e₂))
    have lhs : R.mul (R.mul (rpow R e₂.2 r) e₂.2) (R.mul (rpow R e₁.2 r) (aOf e₁)) =
               R.mul (R.mul (rpow R e₁.2 r) (rpow R e₂.2 r)) (R.mul e₂.2 (aOf e₁)) := by
      rw [R.mul_assoc (rpow R e₂.2 r), r_mul_lc R e₂.2 (rpow R e₁.2 r),
          ← R.mul_assoc (rpow R e₂.2 r), R.mul_comm (rpow R e₂.2 r) (rpow R e₁.2 r)]
    have rhs : R.mul (R.mul (rpow R e₁.2 r) e₁.2) (R.mul (rpow R e₂.2 r) (aOf e₂)) =
               R.mul (R.mul (rpow R e₁.2 r) (rpow R e₂.2 r)) (R.mul e₁.2 (aOf e₂)) := by
      rw [R.mul_assoc (rpow R e₁.2 r), r_mul_lc R e₁.2 (rpow R e₂.2 r), ← R.mul_assoc]
    rw [lhs, rhs, heq]
  -- Step 4: Raise g^N = listSum (L.map (c * f)) to a power M so g^(N*M) = ∑ d_j * (e_j.2)^(r+1).
  rcases rpow_listSum_in_genIdeal_rpow R r (L.map fun p => R.mul p.1 p.2) with ⟨M, hM⟩
  -- Every generator (c*f)^(r+1) = c^(r+1) * f^(r+1) lies in genIdeal of { e.2^(r+1) | e ∈ L }.
  let S₂ (y : R.carrier) : Prop := ∃ e ∈ L, y = rpow R e.2 (r + 1)
  have hM2 : (genIdeal R S₂).mem (rpow R (listSum R (L.map fun p => R.mul p.1 p.2)) M) := by
    apply genIdeal_le R _ (genIdeal R S₂) _ hM
    intro y ⟨x, hx, hy⟩
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    rw [hy, rpow_mul_distrib]
    exact (genIdeal R S₂).mul_mem (rpow R e.1 (r + 1)) (genIdeal_subset R S₂ ⟨e, he, rfl⟩)
  rw [← hgSum] at hM2
  -- Rewrite rpow (rpow g N) M = rpow g (N * M)
  have hrpow_mul : ∀ m n : Nat, rpow R (rpow R g m) n = rpow R g (m * n) := by
    intro m n
    induction n with
    | zero => simp [rpow]
    | succ k ih =>
      show R.mul (rpow R (rpow R g m) k) (rpow R g m) = rpow R g (m * (k + 1))
      rw [ih, ← rpow_add, Nat.mul_succ]
  rw [hrpow_mul] at hM2
  rcases hM2 with ⟨D, hD, hgNM⟩
  -- For each pair d ∈ D, pick witness e ∈ L with d.2 = e.2^(r+1).
  let _ : DecidablePred (fun d => d ∈ D) := Classical.decPred _
  let eOf (d : R.carrier × R.carrier) : R.carrier × R.carrier :=
    if hd : d ∈ D then Classical.choose (hD d hd) else (R.zero, R.one)
  have heOf_mem : ∀ d (hd : d ∈ D), eOf d ∈ L := fun d hd => by
    simp only [eOf, dif_pos hd]
    exact (Classical.choose_spec (hD d hd)).1
  have heOf_eq : ∀ d (hd : d ∈ D), d.2 = rpow R (eOf d).2 (r + 1) := fun d hd => by
    simp only [eOf, dif_pos hd]
    exact (Classical.choose_spec (hD d hd)).2
  let aGlob : R.carrier :=
    listSum R (D.map fun d => R.mul d.1 (R.mul (rpow R (eOf d).2 r) (aOf (eOf d))))
  refine ⟨N * M, aGlob, fun p hp => ?_⟩
  -- Since g^(N*M) ∉ p, some term in D has (eOf d).2 ∉ p.
  have hnotp : ¬ p.toIdeal.mem (listSum R (D.map fun d => R.mul d.1 d.2)) := by
    rw [← hgNM]
    exact rpow_not_mem R p hp (N * M)
  have hexD : ∃ d ∈ D, ¬ p.toIdeal.mem (eOf d).2 := by
    by_contra hall
    apply hnotp
    apply ideal_listSum_mem R p.toIdeal
    intro x hx
    rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
    have hmem_e : p.toIdeal.mem (eOf d).2 := by
      by_contra hne
      exact hall ⟨d, hd, hne⟩
    rw [heOf_eq d hd]
    apply p.toIdeal.mul_mem d.1
    show p.toIdeal.mem (R.mul (rpow R (eOf d).2 r) (eOf d).2)
    exact p.toIdeal.mul_mem _ hmem_e
  rcases hexD with ⟨d₀, hd₀, hpd₀⟩
  let e₀ := eOf d₀
  have he₀L : e₀ ∈ L := heOf_mem d₀ hd₀
  -- Show (e₀.2)^(r+1) * aGlob = g^(N*M) * ((e₀.2)^r * aOf e₀).
  have hKey : R.mul (rpow R e₀.2 (r + 1)) aGlob =
      R.mul (rpow R g (N * M)) (R.mul (rpow R e₀.2 r) (aOf e₀)) := by
    rw [hgNM, R.mul_comm (listSum R _), listSum_mul_left, listSum_mul_left,
        List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro d hd
    dsimp only [Function.comp]
    rw [r_mul_lc R (rpow R e₀.2 (r + 1)) d.1, heOf_eq d hd,
        r_mul_lc R (R.mul (rpow R e₀.2 r) (aOf e₀)) d.1,
        R.mul_comm (R.mul (rpow R e₀.2 r) (aOf e₀)) (rpow R (eOf d).2 (r + 1))]
    congr 1
    exact hCompat (eOf d) (heOf_mem d hd) e₀ he₀L
  rw [haOf_spec e₀ he₀L p hpd₀]
  exact @Quotient.sound _ (locPrimeSetoid R p) _ _ ⟨rpow R e₀.2 r, rpow_not_mem R p hpd₀ r, by
    show R.mul (rpow R e₀.2 r) (R.mul (rpow R g (N * M)) (aOf e₀)) =
         R.mul (rpow R e₀.2 r) (R.mul e₀.2 aGlob)
    rw [r_mul_lc R (rpow R e₀.2 r) (rpow R g (N * M)) (aOf e₀),
        ← R.mul_assoc (rpow R e₀.2 r) e₀.2 aGlob]
    exact hKey.symm⟩


/-! ## Part 3: Principal Opens, Sheaf Gluing of Inverses, and Local-to-Global Isomorphisms -/

private theorem principalOpen_isOpen_pf (X : LocallyRingedSpace) (U : X.carrier → Prop)
    (hU : X.isOpen U) (s : (X.sec U hU).carrier) :
    X.isOpen (principalOpen X U hU s) := by
  let S : (X.carrier → Prop) → Prop := fun V =>
    X.isOpen V ∧ ∀ y, V y → principalOpen X U hU s y
  have hEq : principalOpen X U hU s = fun x => ∃ V, S V ∧ V x := by
    funext x
    apply propext
    constructor
    · rintro ⟨hxU, y, hy⟩
      rcases X.germ_surj x y with ⟨W, hW, hxW, t, ht⟩
      let UW : X.carrier → Prop := fun z => U z ∧ W z
      have hUW : X.isOpen UW := X.isOpen_inter U W hU hW
      have hprod : (X.germ hUW x ⟨hxU, hxW⟩).toFun
          ((X.sec UW hUW).mul ((X.res hU hUW (fun _ h => h.1)).toFun s)
                              ((X.res hW hUW (fun _ h => h.2)).toFun t)) =
          (X.germ hUW x ⟨hxU, hxW⟩).toFun (X.sec UW hUW).one := by
        rw [(X.germ hUW x ⟨hxU, hxW⟩).map_mul, (X.germ hUW x ⟨hxU, hxW⟩).map_one,
            X.germ_res, X.germ_res, ht, hy]
      rcases X.germ_eq hUW x ⟨hxU, hxW⟩ _ _ hprod with ⟨V, hV, hVUW, hxV, hresEq⟩
      refine ⟨V, ⟨hV, fun z hz => ⟨(hVUW z hz).1, (X.germ hW z (hVUW z hz).2).toFun t, ?_⟩⟩, hxV⟩
      have hg := congrArg (X.germ hV z hz).toFun hresEq
      rw [X.germ_res, X.germ_res, (X.germ hUW z (hVUW z hz)).map_mul,
          (X.germ hUW z (hVUW z hz)).map_one, X.germ_res, X.germ_res] at hg
      exact hg
    · rintro ⟨V, ⟨_, hsub⟩, hxV⟩
      exact hsub x hxV
  rw [hEq]
  exact X.isOpen_sUnion S (fun _ hSV => hSV.1)

private theorem lrs_sec_eq_of_germs (X : LocallyRingedSpace) {U : X.carrier → Prop}
    (hU : X.isOpen U) (s t : (X.sec U hU).carrier)
    (h : ∀ x (hx : U x), (X.germ hU x hx).toFun s = (X.germ hU x hx).toFun t) : s = t := by
  let I := { x : X.carrier // U x }
  have hex : ∀ i : I, ∃ V, ∃ hV : X.isOpen V, ∃ hVU : (∀ y, V y → U y), V i.1 ∧
      (X.res hU hV hVU).toFun s = (X.res hU hV hVU).toFun t :=
    fun i => X.germ_eq hU i.1 i.2 s t (h i.1 i.2)
  let V : I → X.carrier → Prop := fun i => Classical.choose (hex i)
  have hV : ∀ i, X.isOpen (V i) := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hVU : ∀ i x, V i x → U x := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex i)))
  have hspec : ∀ i, V i i.1 ∧
      (X.res hU (hV i) (hVU i)).toFun s = (X.res hU (hV i) (hVU i)).toFun t := fun i =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex i)))
  exact X.sheaf_sep hU I V hV hVU (fun x hx => ⟨⟨x, hx⟩, (hspec ⟨x, hx⟩).1⟩) s t
    (fun i => (hspec i).2)

private theorem isUnit_of_stalk_units (X : LocallyRingedSpace) {U : X.carrier → Prop}
    (hU : X.isOpen U) (s : (X.sec U hU).carrier)
    (h : ∀ x (hx : U x), IsUnit (X.stalk x).toRing ((X.germ hU x hx).toFun s)) :
    IsUnit (X.sec U hU) s := by
  let I := { x : X.carrier // U x }
  have hex : ∀ i : I, ∃ V, ∃ hV : X.isOpen V, ∃ hVU : (∀ y, V y → U y), V i.1 ∧
      ∃ t : (X.sec V hV).carrier,
        (X.sec V hV).mul ((X.res hU hV hVU).toFun s) t = (X.sec V hV).one := by
    intro i
    rcases h i.1 i.2 with ⟨y, hy⟩
    rcases X.germ_surj i.1 y with ⟨W, hW, hxW, t, ht⟩
    let UW : X.carrier → Prop := fun z => U z ∧ W z
    have hUW : X.isOpen UW := X.isOpen_inter U W hU hW
    have hprod : (X.germ hUW i.1 ⟨i.2, hxW⟩).toFun
        ((X.sec UW hUW).mul ((X.res hU hUW (fun _ p => p.1)).toFun s)
                            ((X.res hW hUW (fun _ p => p.2)).toFun t)) =
        (X.germ hUW i.1 ⟨i.2, hxW⟩).toFun (X.sec UW hUW).one := by
      rw [(X.germ hUW i.1 ⟨i.2, hxW⟩).map_mul, (X.germ hUW i.1 ⟨i.2, hxW⟩).map_one,
          X.germ_res, X.germ_res, ht, hy]
    rcases X.germ_eq hUW i.1 ⟨i.2, hxW⟩ _ _ hprod with ⟨V, hV, hVUW, hxV, hresEq⟩
    refine ⟨V, hV, fun y hy => (hVUW y hy).1, hxV,
            (X.res hW hV (fun y hy => (hVUW y hy).2)).toFun t, ?_⟩
    rw [(X.res hUW hV hVUW).map_mul, (X.res hUW hV hVUW).map_one,
        X.res_comp, X.res_comp] at hresEq
    exact hresEq
  let V : I → X.carrier → Prop := fun i => Classical.choose (hex i)
  have hV : ∀ i, X.isOpen (V i) := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hVU : ∀ i x, V i x → U x := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex i)))
  have hVi : ∀ i, V i i.1 := fun i =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex i)))).1
  let locInv : ∀ i, (X.sec (V i) (hV i)).carrier := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex i)))).2
  have hlocInv : ∀ i, (X.sec (V i) (hV i)).mul ((X.res hU (hV i) (hVU i)).toFun s) (locInv i) =
      (X.sec (V i) (hV i)).one := fun i =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex i)))).2
  have hcompat : ∀ i j,
      (X.res (hV i) (X.isOpen_inter _ _ (hV i) (hV j)) (fun _ p => p.1)).toFun (locInv i) =
      (X.res (hV j) (X.isOpen_inter _ _ (hV i) (hV j)) (fun _ p => p.2)).toFun (locInv j) := by
    intro i j
    let W := fun x => V i x ∧ V j x
    let hW := X.isOpen_inter _ _ (hV i) (hV j)
    apply unit_inv_unique (X.sec W hW) (a := (X.res hU hW (fun x hx => hVU i x hx.1)).toFun s)
    · have hi := congrArg (X.res (hV i) hW (fun _ p => p.1)).toFun (hlocInv i)
      rw [(X.res (hV i) hW (fun _ p => p.1)).map_mul, (X.res (hV i) hW (fun _ p => p.1)).map_one,
          X.res_comp] at hi
      exact hi
    · have hj := congrArg (X.res (hV j) hW (fun _ p => p.2)).toFun (hlocInv j)
      rw [(X.res (hV j) hW (fun _ p => p.2)).map_mul, (X.res (hV j) hW (fun _ p => p.2)).map_one,
          X.res_comp] at hj
      exact hj
  rcases X.sheaf_glue hU I V hV hVU (fun x hx => ⟨⟨x, hx⟩, hVi ⟨x, hx⟩⟩) locInv hcompat with ⟨t, ht⟩
  refine ⟨t, X.sheaf_sep hU I V hV hVU (fun x hx => ⟨⟨x, hx⟩, hVi ⟨x, hx⟩⟩) _ _ (fun i => ?_)⟩
  rw [(X.res hU (hV i) (hVU i)).map_mul, (X.res hU (hV i) (hVU i)).map_one, ht i]
  exact hlocInv i

/-- Any morphism of locally ringed spaces that is a homeomorphism (open bijection) and
    induces bijections on all stalks also induces bijections on all rings of sections. -/
private theorem homeo_stalkBij_implies_secBij {X Y : LocallyRingedSpace} (f : LRSMap X Y)
    (hinj : ∀ x₁ x₂, f.toFun x₁ = f.toFun x₂ → x₁ = x₂)
    (hsurj : ∀ y, ∃ x, f.toFun x = y)
    (hopen : ∀ U, X.isOpen U → Y.isOpen (fun y => ∃ x, U x ∧ f.toFun x = y))
    (hstalk : ∀ x,
      (∀ a b, (f.stalkMap x).toFun a = (f.stalkMap x).toFun b → a = b) ∧
      (∀ b, ∃ a, (f.stalkMap x).toFun a = b)) :
    ∀ V (hV : Y.isOpen V),
      (∀ a b, (f.secMap V hV).toFun a = (f.secMap V hV).toFun b → a = b) ∧
      (∀ b, ∃ a, (f.secMap V hV).toFun a = b) := by
  have hsecInj : ∀ V (hV : Y.isOpen V) a b,
      (f.secMap V hV).toFun a = (f.secMap V hV).toFun b → a = b := by
    intro V hV a b hEq
    apply lrs_sec_eq_of_germs Y hV
    intro y hy
    rcases hsurj y with ⟨x, rfl⟩
    apply (hstalk x).1
    rw [f.stalkMap_germ hV x hy a, f.stalkMap_germ hV x hy b, hEq]
  intro V hV
  refine ⟨hsecInj V hV, fun u => ?_⟩
  let I := { y : Y.carrier // V y }
  have hex : ∀ i : I, ∃ W, ∃ hW : Y.isOpen W, ∃ hWV : (∀ z, W z → V z), W i.1 ∧
      ∃ s : (Y.sec W hW).carrier,
        (f.secMap W hW).toFun s =
          (X.res (f.continuous V hV) (f.continuous W hW) (fun x hx => hWV (f.toFun x) hx)).toFun u := by
    intro i
    rcases hsurj i.1 with ⟨x, hfx⟩
    have hxV : V (f.toFun x) := hfx.symm ▸ i.2
    rcases (hstalk x).2 ((X.germ (f.continuous V hV) x hxV).toFun u) with ⟨g, hg⟩
    rcases Y.germ_surj (f.toFun x) g with ⟨W₁, hW₁, hfxW₁, s₁, hs₁⟩
    let W₂ : Y.carrier → Prop := fun z => V z ∧ W₁ z
    have hW₂ : Y.isOpen W₂ := Y.isOpen_inter V W₁ hV hW₁
    let s₂ := (Y.res hW₁ hW₂ (fun _ p => p.2)).toFun s₁
    have hgermEq : (X.germ (f.continuous W₂ hW₂) x ⟨hxV, hfxW₁⟩).toFun ((f.secMap W₂ hW₂).toFun s₂) =
        (X.germ (f.continuous W₂ hW₂) x ⟨hxV, hfxW₁⟩).toFun
          ((X.res (f.continuous V hV) (f.continuous W₂ hW₂) (fun _ p => p.1)).toFun u) := by
      rw [← f.stalkMap_germ hW₂ x ⟨hxV, hfxW₁⟩ s₂, Y.germ_res, hs₁, hg, X.germ_res]
    rcases X.germ_eq (f.continuous W₂ hW₂) x ⟨hxV, hfxW₁⟩ _ _ hgermEq with ⟨U', hU', hU'sub, hxU', hresEq⟩
    let W : Y.carrier → Prop := fun z => ∃ x', U' x' ∧ f.toFun x' = z
    have hW : Y.isOpen W := hopen U' hU'
    have hWW₂ : ∀ z, W z → W₂ z := fun z ⟨x', hx', hEq⟩ => hEq ▸ hU'sub x' hx'
    have hWV : ∀ z, W z → V z := fun z hz => (hWW₂ z hz).1
    have hPreEq : (fun x' => W (f.toFun x')) = U' := by
      funext x'
      apply propext
      exact ⟨fun ⟨x'', hx'', hEq⟩ => (hinj x'' x' hEq) ▸ hx'', fun hx' => ⟨x', hx', rfl⟩⟩
    refine ⟨W, hW, hWV, ⟨x, hxU', hfx⟩, (Y.res hW₂ hW hWW₂).toFun s₂, ?_⟩
    rw [← f.secMap_res hW₂ hW hWW₂ s₂]
    have htr : ∀ (A B : X.carrier → Prop) (hAB : A = B) (hA : X.isOpen A) (hB : X.isOpen B)
        (hAW₂ : ∀ z, A z → W₂ (f.toFun z)) (hBW₂ : ∀ z, B z → W₂ (f.toFun z))
        (hBV : ∀ z, B z → V (f.toFun z)),
        (X.res (f.continuous W₂ hW₂) hA hAW₂).toFun ((f.secMap W₂ hW₂).toFun s₂) =
        (X.res (f.continuous W₂ hW₂) hA hAW₂).toFun
          ((X.res (f.continuous V hV) (f.continuous W₂ hW₂) (fun _ p => p.1)).toFun u) →
        (X.res (f.continuous W₂ hW₂) hB hBW₂).toFun ((f.secMap W₂ hW₂).toFun s₂) =
        (X.res (f.continuous V hV) hB hBV).toFun u := by
      intro A B hAB
      subst hAB
      intro hA hB hAW₂ hBW₂ hBV hEq
      rw [X.res_comp] at hEq
      exact hEq
    exact htr U' (fun x' => W (f.toFun x')) hPreEq.symm hU' (f.continuous W hW) hU'sub
      (fun x' hx' => hWW₂ (f.toFun x') hx') (fun x' hx' => hWV (f.toFun x') hx') hresEq
  let W : I → Y.carrier → Prop := fun i => Classical.choose (hex i)
  have hW : ∀ i, Y.isOpen (W i) := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hWV : ∀ i z, W i z → V z := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex i)))
  have hWi : ∀ i, W i i.1 := fun i =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex i)))).1
  let s : ∀ i, (Y.sec (W i) (hW i)).carrier := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex i)))).2
  have hs : ∀ i, (f.secMap (W i) (hW i)).toFun (s i) =
      (X.res (f.continuous V hV) (f.continuous (W i) (hW i)) (fun x hx => hWV i (f.toFun x) hx)).toFun u :=
    fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex i)))).2
  have hcompat : ∀ i j,
      (Y.res (hW i) (Y.isOpen_inter _ _ (hW i) (hW j)) (fun _ p => p.1)).toFun (s i) =
      (Y.res (hW j) (Y.isOpen_inter _ _ (hW i) (hW j)) (fun _ p => p.2)).toFun (s j) := by
    intro i j
    apply hsecInj _ (Y.isOpen_inter _ _ (hW i) (hW j))
    rw [← f.secMap_res (hW i) (Y.isOpen_inter _ _ (hW i) (hW j)) (fun _ p => p.1),
        ← f.secMap_res (hW j) (Y.isOpen_inter _ _ (hW i) (hW j)) (fun _ p => p.2),
        hs i, hs j, X.res_comp, X.res_comp]
  rcases Y.sheaf_glue hV I W hW hWV (fun y hy => ⟨⟨y, hy⟩, hWi ⟨y, hy⟩⟩) s hcompat with ⟨a, ha⟩
  refine ⟨a, X.sheaf_sep (f.continuous V hV) I (fun i x => W i (f.toFun x))
    (fun i => f.continuous (W i) (hW i)) (fun i x hx => hWV i (f.toFun x) hx)
    (fun x hx => ⟨⟨f.toFun x, hx⟩, hWi ⟨f.toFun x, hx⟩⟩) _ _ (fun i => ?_)⟩
  rw [f.secMap_res hV (hW i) (hWV i) a, ha i, hs i]

/-! ## Part 4: Canonical Morphism `X → Spec Γ(X, O_X)` and Its Uniqueness -/

private noncomputable def canonicalSpecMap (X : LocallyRingedSpace) : LRSMap X (Spec (globalSec X)) :=
  let A := X.sec (fun _ => True) X.isOpen_univ
  let toF : X.carrier → PrimeIdeal A := fun x => {
    toIdeal := {
      mem := fun a => ¬ IsUnit (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun a)
      zero_mem := fun ⟨y, hy⟩ => by
        rw [hom_map_zero, r_zero_mul] at hy
        exact (X.stalk x).nontrivial hy.symm
      add_mem := fun {_ _} ha hb hab => by
        rw [(X.germ X.isOpen_univ x trivial).map_add] at hab
        rcases (X.stalk x).isLocal _ _ hab with h1 | h2
        · exact ha h1
        · exact hb h2
      mul_mem := fun r {_} ha ⟨y, hy⟩ => by
        rw [(X.germ X.isOpen_univ x trivial).map_mul, (X.stalk x).toRing.mul_comm] at hy
        exact ha ⟨(X.stalk x).toRing.mul y ((X.germ X.isOpen_univ x trivial).toFun r), by
          rw [← (X.stalk x).toRing.mul_assoc, (X.stalk x).toRing.mul_comm] at hy
          exact hy⟩
    }
    one_not_mem := fun h => h ⟨(X.stalk x).toRing.one, by
      rw [(X.germ X.isOpen_univ x trivial).map_one, (X.stalk x).toRing.one_mul]⟩
    mul_mem_or := fun {a b} hab => by
      by_cases ha : IsUnit (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun a)
      · right
        intro hb
        apply hab
        rcases ha with ⟨ya, hya⟩
        rcases hb with ⟨yb, hyb⟩
        refine ⟨(X.stalk x).toRing.mul ya yb, ?_⟩
        rw [(X.germ X.isOpen_univ x trivial).map_mul, (X.stalk x).toRing.mul_assoc,
            r_mul_lc _ _ ya yb, ← (X.stalk x).toRing.mul_assoc, hya,
            (X.stalk x).toRing.one_mul, hyb]
      · exact Or.inl ha
  }
  have hCont : ∀ V, (Spec A).isOpen V → X.isOpen (fun x => V (toF x)) := by
    intro V hV
    let S : (X.carrier → Prop) → Prop := fun U =>
      ∃ s : A.carrier, (∀ q : PrimeIdeal A, ¬ q.toIdeal.mem s → V q) ∧
        U = principalOpen X (fun _ => True) X.isOpen_univ s
    have hEq : (fun x => V (toF x)) = fun x => ∃ U, S U ∧ U x := by
      funext x
      apply propext
      constructor
      · intro hx
        rcases hV (toF x) hx with ⟨s, hs, hsub⟩
        have hunit : IsUnit (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun s) := by
          by_contra hnu; exact hs hnu
        exact ⟨principalOpen X (fun _ => True) X.isOpen_univ s, ⟨s, hsub, rfl⟩, ⟨trivial, hunit⟩⟩
      · rintro ⟨_, ⟨s, hsub, rfl⟩, ⟨_, hunit⟩⟩
        exact hsub (toF x) (fun h => h hunit)
    rw [hEq]
    exact X.isOpen_sUnion S (fun _ ⟨s, _, hU⟩ => hU ▸ principalOpen_isOpen_pf X _ X.isOpen_univ s)
  let stalkM : ∀ x, RingHom (locAtPrime A (toF x)).toRing (X.stalk x).toRing := fun x =>
    let γ := X.germ X.isOpen_univ x trivial
    let invOf : ∀ (s : { s : A.carrier // ¬ (toF x).toIdeal.mem s }), (X.stalk x).toRing.carrier :=
      fun s => Classical.choose (Classical.not_not.mp s.2)
    have hinv : ∀ s, (X.stalk x).toRing.mul (γ.toFun s.1) (invOf s) = (X.stalk x).toRing.one :=
      fun s => Classical.choose_spec (Classical.not_not.mp s.2)
    let fFun : (locAtPrime A (toF x)).toRing.carrier → (X.stalk x).toRing.carrier :=
      @Quotient.lift _ _ (locPrimeSetoid A (toF x))
        (fun pair => (X.stalk x).toRing.mul (γ.toFun pair.1) (invOf pair.2))
        (fun a b ⟨u, hu, heq⟩ => by
          have huUnit : IsUnit (X.stalk x).toRing (γ.toFun u) := Classical.not_not.mp hu
          have h1 := congrArg γ.toFun heq
          rw [γ.map_mul, γ.map_mul, γ.map_mul, γ.map_mul] at h1
          have h2 := unit_mul_cancel (X.stalk x).toRing huUnit h1
          have h3 := congrArg (fun z => (X.stalk x).toRing.mul z
              ((X.stalk x).toRing.mul (invOf a.2) (invOf b.2))) h2
          have lhs : (X.stalk x).toRing.mul ((X.stalk x).toRing.mul (γ.toFun b.2.1) (γ.toFun a.1))
              ((X.stalk x).toRing.mul (invOf a.2) (invOf b.2)) =
              (X.stalk x).toRing.mul (γ.toFun a.1) (invOf a.2) := by
            rw [(X.stalk x).toRing.mul_assoc,
                (X.stalk x).toRing.mul_comm (invOf a.2) (invOf b.2),
                r_mul_lc _ (γ.toFun a.1),
                ← (X.stalk x).toRing.mul_assoc (γ.toFun b.2.1), hinv b.2,
                (X.stalk x).toRing.one_mul, (X.stalk x).toRing.mul_comm]
          have rhs : (X.stalk x).toRing.mul ((X.stalk x).toRing.mul (γ.toFun a.2.1) (γ.toFun b.1))
              ((X.stalk x).toRing.mul (invOf a.2) (invOf b.2)) =
              (X.stalk x).toRing.mul (γ.toFun b.1) (invOf b.2) := by
            rw [(X.stalk x).toRing.mul_assoc, r_mul_lc _ (γ.toFun b.1),
                ← (X.stalk x).toRing.mul_assoc (γ.toFun a.2.1), hinv a.2,
                (X.stalk x).toRing.one_mul, (X.stalk x).toRing.mul_comm]
          rw [lhs, rhs] at h3
          exact h3)
    {
      toFun := fFun
      map_one := by
        show (X.stalk x).toRing.mul (γ.toFun A.one) (invOf ⟨A.one, (toF x).one_not_mem⟩) = (X.stalk x).toRing.one
        exact hinv ⟨A.one, (toF x).one_not_mem⟩
      map_add := fun q₁ q₂ => by
        refine Quotient.inductionOn q₁ fun a => Quotient.inductionOn q₂ fun b => ?_
        show (X.stalk x).toRing.mul (γ.toFun (A.add (A.mul b.2.1 a.1) (A.mul a.2.1 b.1)))
               (invOf ⟨A.mul a.2.1 b.2.1, prime_mul_not_mem A (toF x) a.2.2 b.2.2⟩) =
             (X.stalk x).toRing.add
               ((X.stalk x).toRing.mul (γ.toFun a.1) (invOf a.2))
               ((X.stalk x).toRing.mul (γ.toFun b.1) (invOf b.2))
        have hinvMul : invOf ⟨A.mul a.2.1 b.2.1, prime_mul_not_mem A (toF x) a.2.2 b.2.2⟩ =
            (X.stalk x).toRing.mul (invOf a.2) (invOf b.2) := by
          apply unit_inv_unique (X.stalk x).toRing (a := γ.toFun (A.mul a.2.1 b.2.1))
          · exact hinv ⟨A.mul a.2.1 b.2.1, _⟩
          · rw [γ.map_mul, (X.stalk x).toRing.mul_assoc, r_mul_lc _ (γ.toFun b.2.1),
                ← (X.stalk x).toRing.mul_assoc, hinv a.2, (X.stalk x).toRing.one_mul, hinv b.2]
        rw [hinvMul, γ.map_add, γ.map_mul, γ.map_mul, r_right_distrib]
        congr 1
        · rw [(X.stalk x).toRing.mul_assoc,
              (X.stalk x).toRing.mul_comm (invOf a.2) (invOf b.2),
              r_mul_lc _ (γ.toFun a.1),
              ← (X.stalk x).toRing.mul_assoc (γ.toFun b.2.1), hinv b.2,
              (X.stalk x).toRing.one_mul, (X.stalk x).toRing.mul_comm]
        · rw [(X.stalk x).toRing.mul_assoc, r_mul_lc _ (γ.toFun b.1),
              ← (X.stalk x).toRing.mul_assoc (γ.toFun a.2.1), hinv a.2,
              (X.stalk x).toRing.one_mul, (X.stalk x).toRing.mul_comm]
      map_mul := fun q₁ q₂ => by
        refine Quotient.inductionOn q₁ fun a => Quotient.inductionOn q₂ fun b => ?_
        show (X.stalk x).toRing.mul (γ.toFun (A.mul a.1 b.1))
               (invOf ⟨A.mul a.2.1 b.2.1, prime_mul_not_mem A (toF x) a.2.2 b.2.2⟩) =
             (X.stalk x).toRing.mul
               ((X.stalk x).toRing.mul (γ.toFun a.1) (invOf a.2))
               ((X.stalk x).toRing.mul (γ.toFun b.1) (invOf b.2))
        have hinvMul : invOf ⟨A.mul a.2.1 b.2.1, prime_mul_not_mem A (toF x) a.2.2 b.2.2⟩ =
            (X.stalk x).toRing.mul (invOf a.2) (invOf b.2) := by
          apply unit_inv_unique (X.stalk x).toRing (a := γ.toFun (A.mul a.2.1 b.2.1))
          · exact hinv ⟨A.mul a.2.1 b.2.1, _⟩
          · rw [γ.map_mul, (X.stalk x).toRing.mul_assoc, r_mul_lc _ (γ.toFun b.2.1),
                ← (X.stalk x).toRing.mul_assoc, hinv a.2, (X.stalk x).toRing.one_mul, hinv b.2]
        rw [hinvMul, γ.map_mul, (X.stalk x).toRing.mul_assoc, r_mul_lc _ (γ.toFun b.1),
            ← (X.stalk x).toRing.mul_assoc]
    }
  have hSecEx : ∀ V (hV : (Spec A).isOpen V) (t : ((Spec A).sec V hV).carrier),
      ∃ u : (X.sec (fun x => V (toF x)) (hCont V hV)).carrier,
        ∀ x (hx : V (toF x)),
          (X.germ (hCont V hV) x hx).toFun u = (stalkM x).toFun (t.1 (toF x) hx) := by
    intro V hV t
    let I := { x : X.carrier // V (toF x) }
    have hloc : ∀ i : I, ∃ W, ∃ hW : X.isOpen W, ∃ hWV : (∀ y, W y → V (toF y)), W i.1 ∧
        ∃ u : (X.sec W hW).carrier, ∀ y (hy : W y),
          (X.germ hW y hy).toFun u = (stalkM y).toFun (t.1 (toF y) (hWV y hy)) := by
      intro i
      rcases t.2 (toF i.1) i.2 with ⟨s, hs, hsub, a, b, htab⟩
      let W := principalOpen X (fun _ => True) X.isOpen_univ s
      have hW : X.isOpen W := principalOpen_isOpen_pf X _ X.isOpen_univ s
      have hWV : ∀ y, W y → V (toF y) := fun y ⟨_, hyu⟩ => hsub (toF y) (fun h => h hyu)
      have hWi : W i.1 := ⟨trivial, Classical.not_not.mp hs⟩
      have hbUnit : IsUnit (X.sec W hW) ((X.res X.isOpen_univ hW (fun _ _ => trivial)).toFun b) := by
        apply isUnit_of_stalk_units X hW
        intro y hy
        rw [X.germ_res]
        rcases htab (toF y) (fun h => h hy.2) with ⟨hb, _⟩
        exact Classical.not_not.mp hb
      rcases hbUnit with ⟨binv, hbinv⟩
      let u := (X.sec W hW).mul ((X.res X.isOpen_univ hW (fun _ _ => trivial)).toFun a) binv
      refine ⟨W, hW, hWV, hWi, u, fun y hy => ?_⟩
      rcases htab (toF y) (fun h => h hy.2) with ⟨hb, hteq⟩
      rw [hteq]
      dsimp only [u]
      rw [(X.germ hW y hy).map_mul, X.germ_res]
      have hbg : (X.stalk y).toRing.mul ((X.germ X.isOpen_univ y trivial).toFun b)
          ((X.germ hW y hy).toFun binv) = (X.stalk y).toRing.one := by
        have h1 := congrArg (X.germ hW y hy).toFun hbinv
        rw [(X.germ hW y hy).map_mul, (X.germ hW y hy).map_one, X.germ_res] at h1
        exact h1
      have hinvEq : (X.germ hW y hy).toFun binv =
          Classical.choose (Classical.not_not.mp hb) :=
        unit_inv_unique (X.stalk y).toRing hbg (Classical.choose_spec (Classical.not_not.mp hb))
      rw [hinvEq]
      rfl
    let W : I → X.carrier → Prop := fun i => Classical.choose (hloc i)
    have hW : ∀ i, X.isOpen (W i) := fun i => Classical.choose (Classical.choose_spec (hloc i))
    have hWV : ∀ i y, W i y → V (toF y) := fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc i)))
    have hWi : ∀ i, W i i.1 := fun i =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc i)))).1
    let u : ∀ i, (X.sec (W i) (hW i)).carrier := fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc i)))).2
    have hu : ∀ i y (hy : W i y),
        (X.germ (hW i) y hy).toFun (u i) = (stalkM y).toFun (t.1 (toF y) (hWV i y hy)) := fun i =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc i)))).2
    have hcompat : ∀ i j,
        (X.res (hW i) (X.isOpen_inter _ _ (hW i) (hW j)) (fun _ p => p.1)).toFun (u i) =
        (X.res (hW j) (X.isOpen_inter _ _ (hW i) (hW j)) (fun _ p => p.2)).toFun (u j) := by
      intro i j
      apply lrs_sec_eq_of_germs X (X.isOpen_inter _ _ (hW i) (hW j))
      intro y ⟨hyi, hyj⟩
      rw [X.germ_res, X.germ_res, hu i y hyi, hu j y hyj]
    rcases X.sheaf_glue (hCont V hV) I W hW hWV (fun x hx => ⟨⟨x, hx⟩, hWi ⟨x, hx⟩⟩) u hcompat
      with ⟨uGlob, huGlob⟩
    refine ⟨uGlob, fun x hx => ?_⟩
    have hxW := hWi ⟨x, hx⟩
    rw [← X.germ_res (hCont V hV) (hW ⟨x, hx⟩) (hWV ⟨x, hx⟩) x hxW uGlob, huGlob ⟨x, hx⟩]
    exact hu ⟨x, hx⟩ x hxW
  let secM : ∀ V (hV : (Spec A).isOpen V),
      RingHom ((Spec A).sec V hV) (X.sec (fun x => V (toF x)) (hCont V hV)) := fun V hV => {
    toFun := fun t => Classical.choose (hSecEx V hV t)
    map_one := by
      apply lrs_sec_eq_of_germs X (hCont V hV)
      intro x hx
      rw [Classical.choose_spec (hSecEx V hV _) x hx, (X.germ (hCont V hV) x hx).map_one]
      exact (stalkM x).map_one
    map_add := fun t₁ t₂ => by
      apply lrs_sec_eq_of_germs X (hCont V hV)
      intro x hx
      rw [Classical.choose_spec (hSecEx V hV _) x hx, (X.germ (hCont V hV) x hx).map_add,
          Classical.choose_spec (hSecEx V hV t₁) x hx, Classical.choose_spec (hSecEx V hV t₂) x hx]
      exact (stalkM x).map_add _ _
    map_mul := fun t₁ t₂ => by
      apply lrs_sec_eq_of_germs X (hCont V hV)
      intro x hx
      rw [Classical.choose_spec (hSecEx V hV _) x hx, (X.germ (hCont V hV) x hx).map_mul,
          Classical.choose_spec (hSecEx V hV t₁) x hx, Classical.choose_spec (hSecEx V hV t₂) x hx]
      exact (stalkM x).map_mul _ _
  }
  {
    toFun := toF
    continuous := hCont
    secMap := secM
    secMap_res := fun hV hW hWV t => by
      apply lrs_sec_eq_of_germs X (hCont _ hW)
      intro x hx
      have h1 := Classical.choose_spec (hSecEx _ hV t) x (hWV _ hx)
      have h2 := Classical.choose_spec (hSecEx _ hW (((Spec A).res hV hW hWV).toFun t)) x hx
      rw [X.germ_res]
      exact h1.trans h2.symm
    stalkMap := stalkM
    stalkMap_local := fun x q hq => by
      refine Quotient.inductionOn q (fun pair hunit => ?_) hq
      have haUnit : IsUnit (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun pair.1) := by
        rcases hunit with ⟨y, hy⟩
        refine ⟨(X.stalk x).toRing.mul (Classical.choose (Classical.not_not.mp pair.2.2)) y, ?_⟩
        rw [← (X.stalk x).toRing.mul_assoc]
        exact hy
      have haNotMem : ¬ (toF x).toIdeal.mem pair.1 := fun h => h haUnit
      refine ⟨locPrimeMk A (toF x) pair.2.1 pair.1 haNotMem,
              @Quotient.sound _ (locPrimeSetoid A (toF x)) _ _ ⟨A.one, (toF x).one_not_mem, ?_⟩⟩
      show A.mul A.one (A.mul A.one (A.mul pair.1 pair.2.1)) =
           A.mul A.one (A.mul (A.mul pair.2.1 pair.1) A.one)
      rw [A.one_mul, A.one_mul, A.one_mul, r_mul_one]
      exact A.mul_comm pair.1 pair.2.1
    stalkMap_germ := fun hV x hx s => (Classical.choose_spec (hSecEx _ hV s) x hx).symm
  }

private theorem canonicalSpecMap_isCanonical (X : LocallyRingedSpace) :
    IsCanonicalSpecMap X (canonicalSpecMap X) := by
  intro x a
  dsimp only [canonicalSpecMap, locPrimeMk]
  have hinv1 : Classical.choose (Classical.not_not.mp ((canonicalSpecMap X).toFun x).one_not_mem) =
      (X.stalk x).toRing.one := by
    apply unit_inv_unique (X.stalk x).toRing
      (a := (X.germ X.isOpen_univ x trivial).toFun (globalSec X).one)
    · exact Classical.choose_spec (Classical.not_not.mp ((canonicalSpecMap X).toFun x).one_not_mem)
    · dsimp only [globalSec]
      rw [(X.germ X.isOpen_univ x trivial).map_one, (X.stalk x).toRing.one_mul]
  change (X.stalk x).toRing.mul ((X.germ X.isOpen_univ x trivial).toFun a)
      (Classical.choose (Classical.not_not.mp ((canonicalSpecMap X).toFun x).one_not_mem)) =
    (X.germ X.isOpen_univ x trivial).toFun a
  rw [hinv1, r_mul_one]

private theorem isLRSIsomorphism_of_canonical (X : LocallyRingedSpace)
    (f₁ f₂ : LRSMap X (Spec (globalSec X)))
    (hc₁ : IsCanonicalSpecMap X f₁) (hc₂ : IsCanonicalSpecMap X f₂)
    (hiso : IsLRSIsomorphism f₁) : IsLRSIsomorphism f₂ := by
  have hFun : ∀ x, f₁.toFun x = f₂.toFun x := by
    intro x
    have hmem : ∀ a, (f₁.toFun x).toIdeal.mem a ↔ (f₂.toFun x).toIdeal.mem a := by
      intro a
      have h1 : (f₁.toFun x).toIdeal.mem a ↔ ¬ IsUnit (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun a) := by
        constructor
        · intro ha hu
          rw [← hc₁ x a] at hu
          rcases f₁.stalkMap_local x _ hu with ⟨z, hz⟩
          refine Quotient.inductionOn z (fun pair hmul => ?_) hz
          rcases @Quotient.exact _ (locPrimeSetoid (globalSec X) (f₁.toFun x)) _ _ hmul with ⟨u, hu', heq⟩
          dsimp only at heq
          rw [(globalSec X).one_mul, r_mul_one] at heq
          have hmem1 : (f₁.toFun x).toIdeal.mem ((globalSec X).mul u ((globalSec X).mul (globalSec X).one pair.2.1)) := by
            rw [← heq]
            apply (f₁.toFun x).toIdeal.mul_mem u
            rw [(globalSec X).mul_comm]
            exact (f₁.toFun x).toIdeal.mul_mem pair.1 ha
          rw [(globalSec X).one_mul] at hmem1
          exact prime_mul_not_mem (globalSec X) (f₁.toFun x) hu' pair.2.2 hmem1
        · intro hnu
          by_contra ha
          apply hnu
          rw [← hc₁ x a]
          apply hom_map_isUnit (f₁.stalkMap x)
          refine ⟨locPrimeMk (globalSec X) (f₁.toFun x) (globalSec X).one a ha,
                  @Quotient.sound _ (locPrimeSetoid (globalSec X) (f₁.toFun x)) _ _ ⟨(globalSec X).one, (f₁.toFun x).one_not_mem, ?_⟩⟩
          show (globalSec X).mul (globalSec X).one ((globalSec X).mul (globalSec X).one ((globalSec X).mul a (globalSec X).one)) = (globalSec X).mul (globalSec X).one ((globalSec X).mul ((globalSec X).mul (globalSec X).one a) (globalSec X).one)
          rw [(globalSec X).one_mul, (globalSec X).one_mul, (globalSec X).one_mul, (globalSec X).one_mul, r_mul_one]
      have h2 : (f₂.toFun x).toIdeal.mem a ↔ ¬ IsUnit (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun a) := by
        constructor
        · intro ha hu
          rw [← hc₂ x a] at hu
          rcases f₂.stalkMap_local x _ hu with ⟨z, hz⟩
          refine Quotient.inductionOn z (fun pair hmul => ?_) hz
          rcases @Quotient.exact _ (locPrimeSetoid (globalSec X) (f₂.toFun x)) _ _ hmul with ⟨u, hu', heq⟩
          dsimp only at heq
          rw [(globalSec X).one_mul, r_mul_one] at heq
          have hmem1 : (f₂.toFun x).toIdeal.mem ((globalSec X).mul u ((globalSec X).mul (globalSec X).one pair.2.1)) := by
            rw [← heq]
            apply (f₂.toFun x).toIdeal.mul_mem u
            rw [(globalSec X).mul_comm]
            exact (f₂.toFun x).toIdeal.mul_mem pair.1 ha
          rw [(globalSec X).one_mul] at hmem1
          exact prime_mul_not_mem (globalSec X) (f₂.toFun x) hu' pair.2.2 hmem1
        · intro hnu
          by_contra ha
          apply hnu
          rw [← hc₂ x a]
          apply hom_map_isUnit (f₂.stalkMap x)
          refine ⟨locPrimeMk (globalSec X) (f₂.toFun x) (globalSec X).one a ha,
                  @Quotient.sound _ (locPrimeSetoid (globalSec X) (f₂.toFun x)) _ _ ⟨(globalSec X).one, (f₂.toFun x).one_not_mem, ?_⟩⟩
          show (globalSec X).mul (globalSec X).one ((globalSec X).mul (globalSec X).one ((globalSec X).mul a (globalSec X).one)) = (globalSec X).mul (globalSec X).one ((globalSec X).mul ((globalSec X).mul (globalSec X).one a) (globalSec X).one)
          rw [(globalSec X).one_mul, (globalSec X).one_mul, (globalSec X).one_mul, (globalSec X).one_mul, r_mul_one]
      exact h1.trans h2.symm
    cases p1 : f₁.toFun x with
    | mk i1 o1 m1 =>
      cases p2 : f₂.toFun x with
      | mk i2 o2 m2 =>
        cases i1 with
        | mk mem1 z1 a1 mm1 =>
          cases i2 with
          | mk mem2 z2 a2 mm2 =>
            have hEqMem : mem1 = mem2 := funext fun a => propext (by
              have hm := hmem a
              rw [p1, p2] at hm
              exact hm)
            subst hEqMem
            rfl
  have hFunEq : f₁.toFun = f₂.toFun := funext hFun
  rcases hiso with ⟨hinj1, hsurj1, hopen1, _, hstalk1⟩
  have hinj2 : ∀ x₁ x₂, f₂.toFun x₁ = f₂.toFun x₂ → x₁ = x₂ := by rw [← hFunEq]; exact hinj1
  have hsurj2 : ∀ y, ∃ x, f₂.toFun x = y := by rw [← hFunEq]; exact hsurj1
  have hopen2 : ∀ U, X.isOpen U → (Spec (globalSec X)).isOpen (fun y => ∃ x, U x ∧ f₂.toFun x = y) := by
    rw [← hFunEq]; exact hopen1
  have hstalk2 : ∀ x,
      (∀ a b, (f₂.stalkMap x).toFun a = (f₂.stalkMap x).toFun b → a = b) ∧
      (∀ b, ∃ a, (f₂.stalkMap x).toFun a = b) := by
    intro x
    have hEqP := hFun x
    -- Every fraction a / s in A_{f₂ x} maps identically under f₁.stalkMap x and f₂.stalkMap x
    have hSame : ∀ a s (hs₂ : ¬ (f₂.toFun x).toIdeal.mem s),
        (f₂.stalkMap x).toFun (locPrimeMk (globalSec X) (f₂.toFun x) a s hs₂) =
        (f₁.stalkMap x).toFun (locPrimeMk (globalSec X) (f₁.toFun x) a s (hEqP.symm ▸ hs₂)) := by
      intro a s hs₂
      have hs₁ : ¬ (f₁.toFun x).toIdeal.mem s := hEqP.symm ▸ hs₂
      have hsUnit : IsUnit (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun s) := by
        rw [← hc₂ x s]
        apply hom_map_isUnit (f₂.stalkMap x)
        refine ⟨locPrimeMk (globalSec X) (f₂.toFun x) (globalSec X).one s hs₂,
                @Quotient.sound _ (locPrimeSetoid (globalSec X) (f₂.toFun x)) _ _ ⟨(globalSec X).one, (f₂.toFun x).one_not_mem, ?_⟩⟩
        show (globalSec X).mul (globalSec X).one ((globalSec X).mul (globalSec X).one ((globalSec X).mul s (globalSec X).one)) = (globalSec X).mul (globalSec X).one ((globalSec X).mul ((globalSec X).mul (globalSec X).one s) (globalSec X).one)
        rw [(globalSec X).one_mul, (globalSec X).one_mul, (globalSec X).one_mul, (globalSec X).one_mul, r_mul_one]
      apply unit_mul_cancel (X.stalk x).toRing hsUnit
      have hL : (X.stalk x).toRing.mul ((X.germ X.isOpen_univ x trivial).toFun s)
          ((f₂.stalkMap x).toFun (locPrimeMk (globalSec X) (f₂.toFun x) a s hs₂)) =
          (X.germ X.isOpen_univ x trivial).toFun a := by
        rw [← hc₂ x s]
        have hmul := (f₂.stalkMap x).map_mul
          (locPrimeMk (globalSec X) (f₂.toFun x) s (globalSec X).one (f₂.toFun x).one_not_mem)
          (locPrimeMk (globalSec X) (f₂.toFun x) a s hs₂)
        have hq : (locAtPrime (globalSec X) (f₂.toFun x)).toRing.mul
            (locPrimeMk (globalSec X) (f₂.toFun x) s (globalSec X).one (f₂.toFun x).one_not_mem)
            (locPrimeMk (globalSec X) (f₂.toFun x) a s hs₂) =
            locPrimeMk (globalSec X) (f₂.toFun x) a (globalSec X).one (f₂.toFun x).one_not_mem :=
          @Quotient.sound _ (locPrimeSetoid (globalSec X) (f₂.toFun x)) _ _ ⟨(globalSec X).one, (f₂.toFun x).one_not_mem, by
            show (globalSec X).mul (globalSec X).one ((globalSec X).mul (globalSec X).one ((globalSec X).mul s a)) = (globalSec X).mul (globalSec X).one ((globalSec X).mul ((globalSec X).mul (globalSec X).one s) a)
            rw [(globalSec X).one_mul, (globalSec X).one_mul, (globalSec X).one_mul, (globalSec X).one_mul]⟩
        exact hmul.symm.trans ((congrArg (f₂.stalkMap x).toFun hq).trans (hc₂ x a))
      have hR : (X.stalk x).toRing.mul ((X.germ X.isOpen_univ x trivial).toFun s)
          ((f₁.stalkMap x).toFun (locPrimeMk (globalSec X) (f₁.toFun x) a s hs₁)) =
          (X.germ X.isOpen_univ x trivial).toFun a := by
        rw [← hc₁ x s]
        have hmul := (f₁.stalkMap x).map_mul
          (locPrimeMk (globalSec X) (f₁.toFun x) s (globalSec X).one (f₁.toFun x).one_not_mem)
          (locPrimeMk (globalSec X) (f₁.toFun x) a s hs₁)
        have hq : (locAtPrime (globalSec X) (f₁.toFun x)).toRing.mul
            (locPrimeMk (globalSec X) (f₁.toFun x) s (globalSec X).one (f₁.toFun x).one_not_mem)
            (locPrimeMk (globalSec X) (f₁.toFun x) a s hs₁) =
            locPrimeMk (globalSec X) (f₁.toFun x) a (globalSec X).one (f₁.toFun x).one_not_mem :=
          @Quotient.sound _ (locPrimeSetoid (globalSec X) (f₁.toFun x)) _ _ ⟨(globalSec X).one, (f₁.toFun x).one_not_mem, by
            show (globalSec X).mul (globalSec X).one ((globalSec X).mul (globalSec X).one ((globalSec X).mul s a)) = (globalSec X).mul (globalSec X).one ((globalSec X).mul ((globalSec X).mul (globalSec X).one s) a)
            rw [(globalSec X).one_mul, (globalSec X).one_mul, (globalSec X).one_mul, (globalSec X).one_mul]⟩
        exact hmul.symm.trans ((congrArg (f₁.stalkMap x).toFun hq).trans (hc₁ x a))
      rw [hL, hR]
    constructor
    · intro q₁ q₂ hEq
      refine Quotient.inductionOn q₁ (fun p1 => Quotient.inductionOn q₂ (fun p2 h => ?_)) hEq
      have h1 : (f₁.stalkMap x).toFun (locPrimeMk (globalSec X) (f₁.toFun x) p1.1 p1.2.1 (hEqP.symm ▸ p1.2.2)) =
                (f₁.stalkMap x).toFun (locPrimeMk (globalSec X) (f₁.toFun x) p2.1 p2.2.1 (hEqP.symm ▸ p2.2.2)) := by
        rw [← hSame p1.1 p1.2.1 p1.2.2, ← hSame p2.1 p2.2.1 p2.2.2]
        exact h
      have h2 := (hstalk1 x).1 _ _ h1
      rcases @Quotient.exact _ (locPrimeSetoid (globalSec X) (f₁.toFun x)) _ _ h2 with ⟨u, hu, hmul⟩
      exact @Quotient.sound _ (locPrimeSetoid (globalSec X) (f₂.toFun x)) _ _ ⟨u, hEqP ▸ hu, hmul⟩
    · intro b
      rcases (hstalk1 x).2 b with ⟨q, hq⟩
      refine Quotient.inductionOn q (fun p1 hp1 => ?_) hq
      refine ⟨locPrimeMk (globalSec X) (f₂.toFun x) p1.1 p1.2.1 (hEqP ▸ p1.2.2), ?_⟩
      rw [hSame p1.1 p1.2.1 (hEqP ▸ p1.2.2)]
      exact hp1
  exact ⟨hinj2, hsurj2, hopen2, homeo_stalkBij_implies_secBij f₂ hinj2 hsurj2 hopen2 hstalk2, hstalk2⟩


/-! ## Part 5: Affineness Criterion (Stacks Project Tag 01QF) -/

private theorem ideal_neg_mem (R : CommRing) (I : Ideal R) {a : R.carrier} (ha : I.mem a) :
    I.mem (R.neg a) := by
  have h := I.mul_mem (R.neg R.one) ha
  rw [r_neg_mul, R.one_mul] at h
  exact h

private theorem r_neg_neg (R : CommRing) (a : R.carrier) : R.neg (R.neg a) = a :=
  r_eq_of_add_neg_eq_zero R (R.add_left_neg (R.neg a))

private theorem specBasicOpen_isOpen (R : CommRing) (g : R.carrier) :
    (Spec R).isOpen (fun p => ¬ p.toIdeal.mem g) :=
  fun _ hq => ⟨g, hq, fun _ h => h⟩

private def specGlobalSec (R : CommRing) (a : R.carrier) :
    ((Spec R).sec (fun _ => True) (Spec R).isOpen_univ).carrier :=
  ⟨fun p _ => locPrimeMk R p a R.one p.one_not_mem,
   fun p _ => ⟨R.one, p.one_not_mem, fun _ _ => trivial, a, R.one, fun q _ => ⟨q.one_not_mem, rfl⟩⟩⟩

private theorem specGlobalSec_add (R : CommRing) (a b : R.carrier) :
    ((Spec R).sec (fun _ => True) (Spec R).isOpen_univ).add (specGlobalSec R a) (specGlobalSec R b) =
    specGlobalSec R (R.add a b) := by
  apply Subtype.ext; funext p; funext _
  exact @Quotient.sound _ (locPrimeSetoid R p) _ _ ⟨R.one, p.one_not_mem, by
    show R.mul R.one (R.mul R.one (R.add (R.mul R.one a) (R.mul R.one b))) =
         R.mul R.one (R.mul (R.mul R.one R.one) (R.add a b))
    rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul, R.one_mul, R.one_mul, R.one_mul]⟩

private theorem specGlobalSec_mul (R : CommRing) (a b : R.carrier) :
    ((Spec R).sec (fun _ => True) (Spec R).isOpen_univ).mul (specGlobalSec R a) (specGlobalSec R b) =
    specGlobalSec R (R.mul a b) := by
  apply Subtype.ext; funext p; funext _
  exact @Quotient.sound _ (locPrimeSetoid R p) _ _ ⟨R.one, p.one_not_mem, by
    show R.mul R.one (R.mul R.one (R.mul a b)) =
         R.mul R.one (R.mul (R.mul R.one R.one) (R.mul a b))
    rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul, R.one_mul]⟩

private def specGlobalRingHom (R : CommRing) :
    RingHom R ((Spec R).sec (fun _ => True) (Spec R).isOpen_univ) := {
  toFun := specGlobalSec R
  map_one := rfl
  map_add := fun a b => (specGlobalSec_add R a b).symm
  map_mul := fun a b => (specGlobalSec_mul R a b).symm
}

private theorem specGlobalRingHom_bij (R : CommRing) :
    (∀ a b, (specGlobalRingHom R).toFun a = (specGlobalRingHom R).toFun b → a = b) ∧
    (∀ t, ∃ a, (specGlobalRingHom R).toFun a = t) := by
  constructor
  · intro a b hab
    have h0 : ∀ p : PrimeIdeal R, ¬ p.toIdeal.mem R.one →
        locPrimeMk R p (R.add a (R.neg b)) R.one p.one_not_mem = (locAtPrime R p).toRing.zero := by
      intro p _
      have hp : locPrimeMk R p a R.one p.one_not_mem = locPrimeMk R p b R.one p.one_not_mem :=
        congrFun (congrFun (congrArg Subtype.val hab) p) trivial
      rcases @Quotient.exact _ (locPrimeSetoid R p) _ _ hp with ⟨u, hu, heq⟩
      dsimp only at heq
      rw [R.one_mul, R.one_mul] at heq
      exact @Quotient.sound _ (locPrimeSetoid R p) _ _ ⟨u, hu, by
        show R.mul u (R.mul R.one (R.add a (R.neg b))) = R.mul u (R.mul R.one R.zero)
        rw [R.one_mul, R.one_mul, R.left_distrib, heq, r_mul_neg, R.add_comm, R.add_left_neg, r_mul_zero]⟩
    rcases spec_basic_inj R R.one (R.add a (R.neg b)) h0 with ⟨k, hk⟩
    rw [rpow_one_base, R.one_mul] at hk
    exact r_eq_of_add_neg_eq_zero R hk
  · intro t
    let t' : ((Spec R).sec (fun p => ¬ p.toIdeal.mem R.one) (specBasicOpen_isOpen R R.one)).carrier :=
      ⟨fun p _ => t.1 p trivial, fun p _ => by
        rcases t.2 p trivial with ⟨s, hs, _, a, b, htab⟩
        exact ⟨s, hs, fun q _ => q.one_not_mem, a, b, htab⟩⟩
    rcases spec_basic_surj R R.one (specBasicOpen_isOpen R R.one) t' with ⟨k, a, ha⟩
    refine ⟨a, Subtype.ext (funext fun p => funext fun _ => ?_)⟩
    have hp : t.1 p trivial = locPrimeMk R p a (rpow R R.one k) (rpow_not_mem R p p.one_not_mem k) :=
      ha p p.one_not_mem
    have hpow : locPrimeMk R p a (rpow R R.one k) (rpow_not_mem R p p.one_not_mem k) =
        locPrimeMk R p a R.one p.one_not_mem :=
      @Quotient.sound _ (locPrimeSetoid R p) _ _ ⟨R.one, p.one_not_mem, by
        show R.mul R.one (R.mul R.one a) = R.mul R.one (R.mul (rpow R R.one k) a)
        rw [rpow_one_base]⟩
    exact (hp.trans hpow).symm

/-- Given an affine open `U ⊆ X` with isomorphism `φ : X|_U ≃ Spec R`, extract the canonical
    ring isomorphism `R ≃ O_X(U)` and compatibility with germs. -/
private theorem affine_ring_correspondence (X : LocallyRingedSpace) (U : X.carrier → Prop)
    (hU : X.isOpen U) (R : CommRing)
    (φ : LRSMap (openSubspace X U hU) (Spec R)) (hφ : IsLRSIsomorphism φ) :
    ∃ (ψInv : RingHom R (X.sec U hU)),
      (∀ a b, ψInv.toFun a = ψInv.toFun b → a = b) ∧
      (∀ t, ∃ a, ψInv.toFun a = t) ∧
      (∀ (x : X.carrier) (hx : U x) (a : R.carrier),
        (X.germ hU x hx).toFun (ψInv.toFun a) =
        (φ.stalkMap ⟨x, hx⟩).toFun (locPrimeMk R (φ.toFun ⟨x, hx⟩) a R.one (φ.toFun ⟨x, hx⟩).one_not_mem)) := by
  let U' : X.carrier → Prop := fun x => ∃ _ : U x, True
  have hU' : X.isOpen U' := (openSubspace X U hU).isOpen_univ
  let resToU : RingHom ((openSubspace X U hU).sec (fun _ => True) (openSubspace X U hU).isOpen_univ) (X.sec U hU) :=
    X.res hU' hU (fun _ hx => ⟨hx, trivial⟩)
  let ψInv : RingHom R (X.sec U hU) := {
    toFun := fun a => resToU.toFun ((φ.secMap (fun _ => True) (Spec R).isOpen_univ).toFun (specGlobalSec R a))
    map_one := by
      have h1 : (φ.secMap (fun _ => True) (Spec R).isOpen_univ).toFun (specGlobalSec R R.one) =
          ((openSubspace X U hU).sec (fun _ => True) (openSubspace X U hU).isOpen_univ).one :=
        (φ.secMap (fun _ => True) (Spec R).isOpen_univ).map_one
      rw [h1, resToU.map_one]
    map_add := fun a b => by
      rw [← specGlobalSec_add, (φ.secMap (fun _ => True) (Spec R).isOpen_univ).map_add, resToU.map_add]
    map_mul := fun a b => by
      rw [← specGlobalSec_mul, (φ.secMap (fun _ => True) (Spec R).isOpen_univ).map_mul, resToU.map_mul]
  }
  have hresInj : ∀ s₁ s₂ : (X.sec U' hU').carrier, resToU.toFun s₁ = resToU.toFun s₂ → s₁ = s₂ := by
    intro s₁ s₂ h
    apply lrs_sec_eq_of_germs X hU'
    intro x ⟨hxU, _⟩
    have h1 := congrArg (X.germ hU x hxU).toFun h
    dsimp only [resToU] at h1
    rw [X.germ_res, X.germ_res] at h1
    exact h1
  have hresSurj : ∀ t : (X.sec U hU).carrier, ∃ s : (X.sec U' hU').carrier, resToU.toFun s = t := by
    intro t
    refine ⟨(X.res hU hU' (fun _ hx => hx.1)).toFun t, ?_⟩
    dsimp only [resToU]
    rw [X.res_comp, X.res_id]
  refine ⟨ψInv, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 := hresInj _ _ hab
    have h2 := (hφ.2.2.2.1 (fun _ => True) (Spec R).isOpen_univ).1 _ _ h1
    exact (specGlobalRingHom_bij R).1 a b h2
  · intro t
    rcases hresSurj t with ⟨s, hs⟩
    rcases (hφ.2.2.2.1 (fun _ => True) (Spec R).isOpen_univ).2 s with ⟨u, hu⟩
    rcases (specGlobalRingHom_bij R).2 u with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have ha' : specGlobalSec R a = u := ha
    change resToU.toFun ((φ.secMap (fun _ => True) (Spec R).isOpen_univ).toFun (specGlobalSec R a)) = t
    rw [ha', hu, hs]
  · intro x hx a
    dsimp only [ψInv, resToU]
    have hgr := X.germ_res hU' hU (fun _ hx' => ⟨hx', trivial⟩) x hx
      ((φ.secMap (fun _ => True) (Spec R).isOpen_univ).toFun (specGlobalSec R a))
    exact hgr.trans (φ.stalkMap_germ (Spec R).isOpen_univ ⟨x, hx⟩ trivial (specGlobalSec R a)).symm

/-- On an affine open `U ⊆ X`, if `s, t ∈ O_X(U)` and `t|_{U_s} = 0`, then `s^k t = 0` in `O_X(U)`. -/
private theorem affine_loc_inj (X : LocallyRingedSpace) (U : X.carrier → Prop) (hU : X.isOpen U)
    (haff : IsAffineOpen X U) (s t : (X.sec U hU).carrier)
    (hUs : X.isOpen (principalOpen X U hU s))
    (hzero : (X.res hU hUs (fun _ hx => hx.1)).toFun t = (X.sec (principalOpen X U hU s) hUs).zero) :
    ∃ k : Nat, (X.sec U hU).mul (rpow (X.sec U hU) s k) t = (X.sec U hU).zero := by
  rcases haff with ⟨hU', R, φ, hφ⟩
  rcases affine_ring_correspondence X U hU R φ hφ with ⟨ψInv, _, hsurj, hgerm⟩
  rcases hsurj s with ⟨rs, hrs⟩
  rcases hsurj t with ⟨rt, hrt⟩
  have hvan : ∀ p : PrimeIdeal R, ¬ p.toIdeal.mem rs →
      locPrimeMk R p rt R.one p.one_not_mem = (locAtPrime R p).toRing.zero := by
    intro p hp
    rcases hφ.2.1 p with ⟨⟨x, hx⟩, hpx⟩
    have hUnit : IsUnit (X.stalk x).toRing ((X.germ hU x hx).toFun s) := by
      rw [← hrs, hgerm x hx rs]
      apply hom_map_isUnit (φ.stalkMap ⟨x, hx⟩)
      have hprs : ¬ (φ.toFun ⟨x, hx⟩).toIdeal.mem rs := by rw [hpx]; exact hp
      refine ⟨locPrimeMk R (φ.toFun ⟨x, hx⟩) R.one rs hprs,
              @Quotient.sound _ (locPrimeSetoid R (φ.toFun ⟨x, hx⟩)) _ _ ⟨R.one, (φ.toFun ⟨x, hx⟩).one_not_mem, ?_⟩⟩
      show R.mul R.one (R.mul R.one (R.mul rs R.one)) = R.mul R.one (R.mul (R.mul R.one rs) R.one)
      rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul, r_mul_one]
    have hxUs : principalOpen X U hU s x := ⟨hx, hUnit⟩
    have htx0 : (X.germ hU x hx).toFun t = (X.stalk x).toRing.zero := by
      rw [← X.germ_res hU hUs (fun _ h => h.1) x hxUs t, hzero, hom_map_zero]
    rw [← hrt, hgerm x hx rt] at htx0
    have hmap0 : (φ.stalkMap ⟨x, hx⟩).toFun (locAtPrime R (φ.toFun ⟨x, hx⟩)).toRing.zero = (X.stalk x).toRing.zero :=
      hom_map_zero (φ.stalkMap ⟨x, hx⟩)
    have hq0 : locPrimeMk R (φ.toFun ⟨x, hx⟩) rt R.one (φ.toFun ⟨x, hx⟩).one_not_mem =
        (locAtPrime R (φ.toFun ⟨x, hx⟩)).toRing.zero :=
      (hφ.2.2.2.2 ⟨x, hx⟩).1 _ _ (htx0.trans hmap0.symm)
    subst hpx
    exact hq0
  rcases spec_basic_inj R rs rt hvan with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← hrs, ← hrt, ← hom_map_rpow ψInv rs k, ← ψInv.map_mul, hk, hom_map_zero]

/-- On an affine open `U ⊆ X`, for any `s ∈ O_X(U)` and `t ∈ O_X(U_s)`, there exist `k` and
    `u ∈ O_X(U)` such that `u|_{U_s} = (s|_{U_s})^k * t`. -/
private theorem affine_loc_surj (X : LocallyRingedSpace) (U : X.carrier → Prop) (hU : X.isOpen U)
    (haff : IsAffineOpen X U) (s : (X.sec U hU).carrier)
    (hUs : X.isOpen (principalOpen X U hU s))
    (t : (X.sec (principalOpen X U hU s) hUs).carrier) :
    ∃ k : Nat, ∃ u : (X.sec U hU).carrier,
      (X.res hU hUs (fun _ hx => hx.1)).toFun u =
      (X.sec (principalOpen X U hU s) hUs).mul
        (rpow (X.sec (principalOpen X U hU s) hUs) ((X.res hU hUs (fun _ hx => hx.1)).toFun s) k) t := by
  rcases haff with ⟨hU', R, φ, hφ⟩
  rcases affine_ring_correspondence X U hU R φ hφ with ⟨ψInv, _, hsurj, hgerm⟩
  rcases hsurj s with ⟨rs, hrs⟩
  let D : PrimeIdeal R → Prop := fun p => ¬ p.toIdeal.mem rs
  have hD : (Spec R).isOpen D := specBasicOpen_isOpen R rs
  have hPreEq : (fun y : { x : X.carrier // U x } => D (φ.toFun y)) =
      (fun y : { x : X.carrier // U x } => principalOpen X U hU s y.1) := by
    funext ⟨x, hx⟩
    apply propext
    constructor
    · intro hDφ
      refine ⟨hx, ?_⟩
      rw [← hrs, hgerm x hx rs]
      apply hom_map_isUnit (φ.stalkMap ⟨x, hx⟩)
      refine ⟨locPrimeMk R (φ.toFun ⟨x, hx⟩) R.one rs hDφ,
              @Quotient.sound _ (locPrimeSetoid R (φ.toFun ⟨x, hx⟩)) _ _ ⟨R.one, (φ.toFun ⟨x, hx⟩).one_not_mem, ?_⟩⟩
      show R.mul R.one (R.mul R.one (R.mul rs R.one)) = R.mul R.one (R.mul (R.mul R.one rs) R.one)
      rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul, r_mul_one]
    · intro ⟨_, hUnit⟩ hmem
      rw [← hrs, hgerm x hx rs] at hUnit
      rcases φ.stalkMap_local ⟨x, hx⟩ _ hUnit with ⟨z, hz⟩
      refine Quotient.inductionOn z (fun pair hmul => ?_) hz
      rcases @Quotient.exact _ (locPrimeSetoid R (φ.toFun ⟨x, hx⟩)) _ _ hmul with ⟨u, hu, heq⟩
      dsimp only at heq
      rw [R.one_mul, r_mul_one] at heq
      have h1 : (φ.toFun ⟨x, hx⟩).toIdeal.mem (R.mul u (R.mul R.one pair.2.1)) := by
        rw [← heq]
        apply (φ.toFun ⟨x, hx⟩).toIdeal.mul_mem u
        rw [R.mul_comm]
        exact (φ.toFun ⟨x, hx⟩).toIdeal.mul_mem pair.1 hmem
      rw [R.one_mul] at h1
      exact prime_mul_not_mem R (φ.toFun ⟨x, hx⟩) hu pair.2.2 h1
  let W : X.carrier → Prop := fun x => ∃ hx : U x, D (φ.toFun ⟨x, hx⟩)
  have hW_eq : W = principalOpen X U hU s := by
    funext x; apply propext
    constructor
    · rintro ⟨hx, hDx⟩; exact (congrFun hPreEq ⟨x, hx⟩).mp hDx
    · intro hxUs; exact ⟨hxUs.1, (congrFun hPreEq ⟨x, hxUs.1⟩).mpr hxUs⟩
  have hW : X.isOpen W := hW_eq.symm ▸ hUs
  let tW : (X.sec W hW).carrier :=
    (X.res hUs hW (fun x hx => hW_eq ▸ hx)).toFun t
  rcases (hφ.2.2.2.1 D hD).2 tW with ⟨tSpec, htSpec⟩
  rcases spec_basic_surj R rs hD tSpec with ⟨k, a, ha⟩
  refine ⟨k, ψInv.toFun a, ?_⟩
  apply lrs_sec_eq_of_germs X hUs
  intro x hxUs
  have hxW : W x := hW_eq.symm ▸ hxUs
  rw [X.germ_res, hgerm x hxUs.1 a]
  have hsGerm : (X.germ hU x hxUs.1).toFun s =
      (φ.stalkMap ⟨x, hxUs.1⟩).toFun (locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) rs R.one (φ.toFun ⟨x, hxUs.1⟩).one_not_mem) := by
    rw [← hrs]; exact hgerm x hxUs.1 rs
  rw [(X.germ hUs x hxUs).map_mul, hom_map_rpow, X.germ_res, hsGerm]
  have hDφ : D (φ.toFun ⟨x, hxUs.1⟩) := hxW.2
  have h1 : tSpec.1 (φ.toFun ⟨x, hxUs.1⟩) hDφ =
      locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) a (rpow R rs k) (rpow_not_mem R (φ.toFun ⟨x, hxUs.1⟩) hDφ k) :=
    ha (φ.toFun ⟨x, hxUs.1⟩) hDφ
  have hmulq : (locAtPrime R (φ.toFun ⟨x, hxUs.1⟩)).toRing.mul
      (locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) (rpow R rs k) R.one (φ.toFun ⟨x, hxUs.1⟩).one_not_mem)
      (tSpec.1 (φ.toFun ⟨x, hxUs.1⟩) hDφ) =
      locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) a R.one (φ.toFun ⟨x, hxUs.1⟩).one_not_mem := by
    rw [h1]
    exact @Quotient.sound _ (locPrimeSetoid R (φ.toFun ⟨x, hxUs.1⟩)) _ _ ⟨R.one, (φ.toFun ⟨x, hxUs.1⟩).one_not_mem, by
      show R.mul R.one (R.mul R.one (R.mul (rpow R rs k) a)) =
           R.mul R.one (R.mul (R.mul R.one (rpow R rs k)) a)
      rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul]⟩
  have h2 := congrArg (φ.stalkMap ⟨x, hxUs.1⟩).toFun hmulq
  have hmapMul := (φ.stalkMap ⟨x, hxUs.1⟩).map_mul
    (locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) (rpow R rs k) R.one (φ.toFun ⟨x, hxUs.1⟩).one_not_mem)
    (tSpec.1 (φ.toFun ⟨x, hxUs.1⟩) hDφ)
  have hpowAll : ∀ m : Nat, (φ.stalkMap ⟨x, hxUs.1⟩).toFun
      (locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) (rpow R rs m) R.one (φ.toFun ⟨x, hxUs.1⟩).one_not_mem) =
      rpow (X.stalk x).toRing
        ((φ.stalkMap ⟨x, hxUs.1⟩).toFun
          (locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) rs R.one (φ.toFun ⟨x, hxUs.1⟩).one_not_mem)) m := by
    intro m
    induction m with
    | zero => exact (φ.stalkMap ⟨x, hxUs.1⟩).map_one
    | succ n ih =>
      have hmul : locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) (R.mul (rpow R rs n) rs) R.one (φ.toFun ⟨x, hxUs.1⟩).one_not_mem =
          (locAtPrime R (φ.toFun ⟨x, hxUs.1⟩)).toRing.mul
            (locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) (rpow R rs n) R.one (φ.toFun ⟨x, hxUs.1⟩).one_not_mem)
            (locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) rs R.one (φ.toFun ⟨x, hxUs.1⟩).one_not_mem) :=
        @Quotient.sound _ (locPrimeSetoid R (φ.toFun ⟨x, hxUs.1⟩)) _ _ ⟨R.one, (φ.toFun ⟨x, hxUs.1⟩).one_not_mem, by
          show R.mul R.one (R.mul (R.mul R.one R.one) (R.mul (rpow R rs n) rs)) =
               R.mul R.one (R.mul R.one (R.mul (rpow R rs n) rs))
          rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul]⟩
      have hsm := (φ.stalkMap ⟨x, hxUs.1⟩).map_mul
        (locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) (rpow R rs n) R.one (φ.toFun ⟨x, hxUs.1⟩).one_not_mem)
        (locPrimeMk R (φ.toFun ⟨x, hxUs.1⟩) rs R.one (φ.toFun ⟨x, hxUs.1⟩).one_not_mem)
      exact (congrArg (φ.stalkMap ⟨x, hxUs.1⟩).toFun hmul).trans (hsm.trans (by rw [ih]; rfl))
  have hpow := hpowAll k
  have h3 : (φ.stalkMap ⟨x, hxUs.1⟩).toFun (tSpec.1 (φ.toFun ⟨x, hxUs.1⟩) hDφ) =
      (X.germ hUs x hxUs).toFun t := by
    have hsg := φ.stalkMap_germ hD ⟨x, hxUs.1⟩ hDφ tSpec
    change (φ.stalkMap ⟨x, hxUs.1⟩).toFun (tSpec.1 (φ.toFun ⟨x, hxUs.1⟩) hDφ) =
           (X.germ hW x hxW).toFun ((φ.secMap D hD).toFun tSpec) at hsg
    rw [hsg, htSpec]
    exact X.germ_res hUs hW (fun y hy => hW_eq ▸ hy) x hxW t
  exact (h2.symm.trans hmapMul).trans (by rw [hpow, h3]; rfl)

private theorem principal_mul_sub_left (X : LocallyRingedSpace)
    (s f : (X.sec (fun _ => True) X.isOpen_univ).carrier) (x : X.carrier)
    (hx : principalOpen X (fun _ => True) X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul s f) x) :
    principalOpen X (fun _ => True) X.isOpen_univ s x := by
  refine ⟨trivial, ?_⟩
  have hu := hx.2
  rw [(X.germ X.isOpen_univ x trivial).map_mul] at hu
  rcases hu with ⟨y, hy⟩
  exact ⟨(X.stalk x).toRing.mul ((X.germ X.isOpen_univ x trivial).toFun f) y, by
    rw [← (X.stalk x).toRing.mul_assoc]; exact hy⟩

private theorem principal_mul_sub_right (X : LocallyRingedSpace)
    (s f : (X.sec (fun _ => True) X.isOpen_univ).carrier) (x : X.carrier)
    (hx : principalOpen X (fun _ => True) X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul s f) x) :
    principalOpen X (fun _ => True) X.isOpen_univ f x := by
  refine ⟨trivial, ?_⟩
  have hu := hx.2
  rw [(X.germ X.isOpen_univ x trivial).map_mul] at hu
  rcases hu with ⟨y, hy⟩
  exact ⟨(X.stalk x).toRing.mul ((X.germ X.isOpen_univ x trivial).toFun s) y, by
    rw [(X.stalk x).toRing.mul_comm ((X.germ X.isOpen_univ x trivial).toFun f),
        (X.stalk x).toRing.mul_assoc, (X.stalk x).toRing.mul_comm y,
        ← (X.stalk x).toRing.mul_assoc]
    exact hy⟩

private theorem principal_inter_mem (X : LocallyRingedSpace)
    (s f : (X.sec (fun _ => True) X.isOpen_univ).carrier) (x : X.carrier)
    (hs : principalOpen X (fun _ => True) X.isOpen_univ s x)
    (hf : principalOpen X (fun _ => True) X.isOpen_univ f x) :
    principalOpen X (fun _ => True) X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul s f) x := by
  refine ⟨trivial, ?_⟩
  rw [(X.germ X.isOpen_univ x trivial).map_mul]
  rcases hs.2 with ⟨y1, hy1⟩
  rcases hf.2 with ⟨y2, hy2⟩
  exact ⟨(X.stalk x).toRing.mul y1 y2, by
    rw [(X.stalk x).toRing.mul_assoc, r_mul_lc _ _ y1 y2,
        ← (X.stalk x).toRing.mul_assoc, hy1, (X.stalk x).toRing.one_mul, hy2]⟩

/-- Localization injectivity on a principal open `X_s` contained in an affine open `U`. -/
private theorem principal_in_affine_inj (X : LocallyRingedSpace)
    (s f : (X.sec (fun _ => True) X.isOpen_univ).carrier)
    (U : X.carrier → Prop) (haff : IsAffineOpen X U)
    (hXsU : ∀ x, principalOpen X (fun _ => True) X.isOpen_univ s x → U x)
    (hXs : X.isOpen (principalOpen X (fun _ => True) X.isOpen_univ s))
    (hXsf : X.isOpen (principalOpen X (fun _ => True) X.isOpen_univ
      ((X.sec (fun _ => True) X.isOpen_univ).mul s f)))
    (t : (X.sec (principalOpen X (fun _ => True) X.isOpen_univ s) hXs).carrier)
    (hzero : (X.res hXs hXsf (principal_mul_sub_left X s f)).toFun t =
      (X.sec (principalOpen X (fun _ => True) X.isOpen_univ
        ((X.sec (fun _ => True) X.isOpen_univ).mul s f)) hXsf).zero) :
    ∃ k : Nat, (X.sec (principalOpen X (fun _ => True) X.isOpen_univ s) hXs).mul
      (rpow (X.sec (principalOpen X (fun _ => True) X.isOpen_univ s) hXs)
        ((X.res X.isOpen_univ hXs (fun _ _ => trivial)).toFun f) k) t =
      (X.sec (principalOpen X (fun _ => True) X.isOpen_univ s) hXs).zero := by
  have hU : X.isOpen U := haff.1
  let sU := (X.res X.isOpen_univ hU (fun _ _ => trivial)).toFun s
  let fU := (X.res X.isOpen_univ hU (fun _ _ => trivial)).toFun f
  have hEqXs : principalOpen X U hU sU = principalOpen X (fun _ => True) X.isOpen_univ s := by
    funext x; apply propext; constructor
    · rintro ⟨hxU, hu⟩; refine ⟨trivial, ?_⟩; dsimp only [sU] at hu; rw [X.germ_res] at hu; exact hu
    · intro hx; refine ⟨hXsU x hx, ?_⟩; dsimp only [sU]; rw [X.germ_res]; exact hx.2
  have hUs : X.isOpen (principalOpen X U hU sU) := hEqXs.symm ▸ hXs
  let t' : (X.sec (principalOpen X U hU sU) hUs).carrier :=
    (X.res hXs hUs (fun x hx => hEqXs ▸ hx)).toFun t
  rcases affine_loc_surj X U hU haff sU hUs t' with ⟨m, u, hu⟩
  have hEqXsf : principalOpen X U hU ((X.sec U hU).mul sU fU) =
      principalOpen X (fun _ => True) X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul s f) := by
    funext x; apply propext; constructor
    · rintro ⟨hxU, hunit⟩
      refine ⟨trivial, ?_⟩
      dsimp only [sU, fU] at hunit
      rw [← (X.res X.isOpen_univ hU (fun _ _ => trivial)).map_mul, X.germ_res] at hunit
      exact hunit
    · intro hx
      refine ⟨hXsU x (principal_mul_sub_left X s f x hx), ?_⟩
      dsimp only [sU, fU]
      rw [← (X.res X.isOpen_univ hU (fun _ _ => trivial)).map_mul, X.germ_res]
      exact hx.2
  have hUsf : X.isOpen (principalOpen X U hU ((X.sec U hU).mul sU fU)) := hEqXsf.symm ▸ hXsf
  have hu0 : (X.res hU hUsf (fun _ h => h.1)).toFun u =
      (X.sec (principalOpen X U hU ((X.sec U hU).mul sU fU)) hUsf).zero := by
    apply lrs_sec_eq_of_germs X hUsf
    intro x hx
    have hxXsf := hEqXsf ▸ hx
    have hxXs := principal_mul_sub_left X s f x hxXsf
    have hxUs : principalOpen X U hU sU x := hEqXs.symm ▸ hxXs
    rw [X.germ_res, hom_map_zero]
    rw [← X.germ_res hU hUs (fun _ h => h.1) x hxUs u, hu, (X.germ hUs x hxUs).map_mul]
    dsimp only [t']
    rw [X.germ_res]
    have ht0 : (X.germ hXs x hxXs).toFun t = (X.stalk x).toRing.zero := by
      rw [← X.germ_res hXs hXsf (principal_mul_sub_left X s f) x hxXsf t, hzero, hom_map_zero]
    rw [ht0, r_mul_zero]
  rcases affine_loc_inj X U hU haff ((X.sec U hU).mul sU fU) u hUsf hu0 with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  apply lrs_sec_eq_of_germs X hXs
  intro x hxXs
  have hxUs : principalOpen X U hU sU x := hEqXs.symm ▸ hxXs
  have hsuPow : IsUnit (X.stalk x).toRing
      (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun s) (k + m)) :=
    isUnit_rpow (X.stalk x).toRing hxXs.2 (k + m)
  rw [hom_map_zero]
  apply unit_mul_cancel (X.stalk x).toRing hsuPow
  rw [r_mul_zero]
  have hkGerm := congrArg (X.germ hU x hxUs.1).toFun hk
  rw [(X.germ hU x hxUs.1).map_mul, hom_map_rpow, (X.germ hU x hxUs.1).map_mul, hom_map_zero] at hkGerm
  dsimp only [sU, fU] at hkGerm
  rw [X.germ_res, X.germ_res, rpow_mul_distrib] at hkGerm
  have huGerm := congrArg (X.germ hUs x hxUs).toFun hu
  rw [X.germ_res, (X.germ hUs x hxUs).map_mul, hom_map_rpow, X.germ_res] at huGerm
  dsimp only [sU, t'] at huGerm
  rw [X.germ_res, X.germ_res] at huGerm
  rw [huGerm] at hkGerm
  rw [(X.germ hXs x hxXs).map_mul, hom_map_rpow, X.germ_res, rpow_add]
  have hre : (X.stalk x).toRing.mul
      ((X.stalk x).toRing.mul (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun s) k)
        (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun s) m))
      ((X.stalk x).toRing.mul (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun f) k)
        ((X.germ hXs x hxXs).toFun t)) =
      (X.stalk x).toRing.mul
        ((X.stalk x).toRing.mul (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun s) k)
          (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun f) k))
        ((X.stalk x).toRing.mul (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun s) m)
          ((X.germ hXs x hxXs).toFun t)) := by
    rw [(X.stalk x).toRing.mul_assoc, r_mul_lc _ (rpow _ _ m), ← (X.stalk x).toRing.mul_assoc]
  rw [hre]
  exact hkGerm

/-- Localization surjectivity on a principal open `X_s` contained in an affine open `U`. -/
private theorem principal_in_affine_surj (X : LocallyRingedSpace)
    (s f : (X.sec (fun _ => True) X.isOpen_univ).carrier)
    (U : X.carrier → Prop) (haff : IsAffineOpen X U)
    (hXsU : ∀ x, principalOpen X (fun _ => True) X.isOpen_univ s x → U x)
    (hXs : X.isOpen (principalOpen X (fun _ => True) X.isOpen_univ s))
    (hXsf : X.isOpen (principalOpen X (fun _ => True) X.isOpen_univ
      ((X.sec (fun _ => True) X.isOpen_univ).mul s f)))
    (t : (X.sec (principalOpen X (fun _ => True) X.isOpen_univ
      ((X.sec (fun _ => True) X.isOpen_univ).mul s f)) hXsf).carrier) :
    ∃ k : Nat, ∃ u : (X.sec (principalOpen X (fun _ => True) X.isOpen_univ s) hXs).carrier,
      (X.res hXs hXsf (principal_mul_sub_left X s f)).toFun u =
      (X.sec (principalOpen X (fun _ => True) X.isOpen_univ
        ((X.sec (fun _ => True) X.isOpen_univ).mul s f)) hXsf).mul
        (rpow (X.sec (principalOpen X (fun _ => True) X.isOpen_univ
          ((X.sec (fun _ => True) X.isOpen_univ).mul s f)) hXsf)
          ((X.res X.isOpen_univ hXsf (fun _ _ => trivial)).toFun f) k) t := by
  have hU : X.isOpen U := haff.1
  let sU := (X.res X.isOpen_univ hU (fun _ _ => trivial)).toFun s
  let fU := (X.res X.isOpen_univ hU (fun _ _ => trivial)).toFun f
  have hEqXsf : principalOpen X U hU ((X.sec U hU).mul sU fU) =
      principalOpen X (fun _ => True) X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul s f) := by
    funext x; apply propext; constructor
    · rintro ⟨hxU, hunit⟩
      refine ⟨trivial, ?_⟩
      dsimp only [sU, fU] at hunit
      rw [← (X.res X.isOpen_univ hU (fun _ _ => trivial)).map_mul, X.germ_res] at hunit
      exact hunit
    · intro hx
      refine ⟨hXsU x (principal_mul_sub_left X s f x hx), ?_⟩
      dsimp only [sU, fU]
      rw [← (X.res X.isOpen_univ hU (fun _ _ => trivial)).map_mul, X.germ_res]
      exact hx.2
  have hUsf : X.isOpen (principalOpen X U hU ((X.sec U hU).mul sU fU)) := hEqXsf.symm ▸ hXsf
  let t' : (X.sec (principalOpen X U hU ((X.sec U hU).mul sU fU)) hUsf).carrier :=
    (X.res hXsf hUsf (fun x hx => hEqXsf ▸ hx)).toFun t
  rcases affine_loc_surj X U hU haff ((X.sec U hU).mul sU fU) hUsf t' with ⟨k, a, ha⟩
  have hsUnitXs : IsUnit (X.sec (principalOpen X (fun _ => True) X.isOpen_univ s) hXs)
      (rpow (X.sec (principalOpen X (fun _ => True) X.isOpen_univ s) hXs)
        ((X.res X.isOpen_univ hXs (fun _ _ => trivial)).toFun s) k) := by
    apply isUnit_rpow
    apply isUnit_of_stalk_units X hXs
    intro x hx
    rw [X.germ_res]
    exact hx.2
  rcases hsUnitXs with ⟨sinv, hsinv⟩
  let u := (X.sec (principalOpen X (fun _ => True) X.isOpen_univ s) hXs).mul
    ((X.res hU hXs hXsU).toFun a) sinv
  refine ⟨k, u, ?_⟩
  apply lrs_sec_eq_of_germs X hXsf
  intro x hxXsf
  have hxUsf : principalOpen X U hU ((X.sec U hU).mul sU fU) x := hEqXsf.symm ▸ hxXsf
  have hxXs := principal_mul_sub_left X s f x hxXsf
  have hsuPow : IsUnit (X.stalk x).toRing
      (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun s) k) :=
    isUnit_rpow (X.stalk x).toRing hxXs.2 k
  apply unit_mul_cancel (X.stalk x).toRing hsuPow
  have hsinvGerm : (X.stalk x).toRing.mul
      (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun s) k)
      ((X.germ hXs x hxXs).toFun sinv) = (X.stalk x).toRing.one := by
    have h1 := congrArg (X.germ hXs x hxXs).toFun hsinv
    rw [(X.germ hXs x hxXs).map_mul, (X.germ hXs x hxXs).map_one, hom_map_rpow, X.germ_res] at h1
    exact h1
  rw [X.germ_res]
  dsimp only [u]
  rw [(X.germ hXs x hxXs).map_mul, X.germ_res,
      (X.stalk x).toRing.mul_comm ((X.germ hU x (hXsU x hxXs)).toFun a),
      ← (X.stalk x).toRing.mul_assoc, hsinvGerm, (X.stalk x).toRing.one_mul]
  have haGerm := congrArg (X.germ hUsf x hxUsf).toFun ha
  rw [X.germ_res, (X.germ hUsf x hxUsf).map_mul, hom_map_rpow, X.germ_res] at haGerm
  dsimp only [sU, fU, t'] at haGerm
  rw [(X.germ hU x hxUsf.1).map_mul, X.germ_res, X.germ_res, rpow_mul_distrib, X.germ_res] at haGerm
  rw [(X.germ hXsf x hxXsf).map_mul, hom_map_rpow, X.germ_res, ← (X.stalk x).toRing.mul_assoc]
  exact haGerm

/-- QCQS localization injectivity. -/
private theorem qcqs_loc_inj (X : LocallyRingedSpace)
    (L : List ((X.sec (fun _ => True) X.isOpen_univ).carrier × (X.sec (fun _ => True) X.isOpen_univ).carrier))
    (hsum : listSum (X.sec (fun _ => True) X.isOpen_univ)
      (L.map (fun p => (X.sec (fun _ => True) X.isOpen_univ).mul p.1 p.2)) =
      (X.sec (fun _ => True) X.isOpen_univ).one)
    (haff : ∀ p ∈ L, ∃ U, IsAffineOpen X U ∧
      ∀ x, principalOpen X (fun _ => True) X.isOpen_univ p.2 x → U x)
    (f a : (X.sec (fun _ => True) X.isOpen_univ).carrier)
    (hXf : X.isOpen (principalOpen X (fun _ => True) X.isOpen_univ f))
    (hzero : (X.res X.isOpen_univ hXf (fun _ _ => trivial)).toFun a =
      (X.sec (principalOpen X (fun _ => True) X.isOpen_univ f) hXf).zero) :
    ∃ N : Nat, (X.sec (fun _ => True) X.isOpen_univ).mul
      (rpow (X.sec (fun _ => True) X.isOpen_univ) f N) a =
      (X.sec (fun _ => True) X.isOpen_univ).zero := by
  have hloc : ∀ p ∈ L, ∃ k : Nat,
      (X.sec (principalOpen X (fun _ => True) X.isOpen_univ p.2)
        (principalOpen_isOpen_pf X _ X.isOpen_univ p.2)).mul
        (rpow (X.sec _ (principalOpen_isOpen_pf X _ X.isOpen_univ p.2))
          ((X.res X.isOpen_univ (principalOpen_isOpen_pf X _ X.isOpen_univ p.2) (fun _ _ => trivial)).toFun f) k)
        ((X.res X.isOpen_univ (principalOpen_isOpen_pf X _ X.isOpen_univ p.2) (fun _ _ => trivial)).toFun a) =
      (X.sec _ (principalOpen_isOpen_pf X _ X.isOpen_univ p.2)).zero := by
    intro p hp
    rcases haff p hp with ⟨U, hUaff, hXsU⟩
    let hXs := principalOpen_isOpen_pf X _ X.isOpen_univ p.2
    let hXsf := principalOpen_isOpen_pf X _ X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul p.2 f)
    apply principal_in_affine_inj X p.2 f U hUaff hXsU hXs hXsf
      ((X.res X.isOpen_univ hXs (fun _ _ => trivial)).toFun a)
    apply lrs_sec_eq_of_germs X hXsf
    intro x hx
    rw [X.germ_res, X.germ_res, hom_map_zero]
    have hxf := principal_mul_sub_right X p.2 f x hx
    rw [← X.germ_res X.isOpen_univ hXf (fun _ _ => trivial) x hxf a, hzero, hom_map_zero]
  have ⟨N, hN⟩ := list_max_nat _ L hloc
  refine ⟨N, ?_⟩
  apply lrs_sec_eq_of_germs X X.isOpen_univ
  intro x _
  have hsum_x : listSum (X.stalk x).toRing
      ((L.map (fun p => (X.sec (fun _ => True) X.isOpen_univ).mul p.1 p.2)).map
        (X.germ X.isOpen_univ x trivial).toFun) = (X.stalk x).toRing.one := by
    rw [← hom_map_listSum, hsum, (X.germ X.isOpen_univ x trivial).map_one]
  have hunit_sum : IsUnit (X.stalk x).toRing
      (listSum (X.stalk x).toRing
        ((L.map (fun p => (X.sec (fun _ => True) X.isOpen_univ).mul p.1 p.2)).map
          (X.germ X.isOpen_univ x trivial).toFun)) :=
    ⟨(X.stalk x).toRing.one, by rw [hsum_x, (X.stalk x).toRing.one_mul]⟩
  rcases localRing_unit_of_listSum_unit (X.stalk x) _ hunit_sum with ⟨z, hzMem, hzUnit⟩
  rcases List.mem_map.mp hzMem with ⟨prod, hprodMem, rfl⟩
  rcases List.mem_map.mp hprodMem with ⟨p, hpL, rfl⟩
  have hpx : principalOpen X (fun _ => True) X.isOpen_univ p.2 x :=
    principal_mul_sub_right X p.1 p.2 x ⟨trivial, hzUnit⟩
  rcases hN p hpL with ⟨k, hkLe, hkEq⟩
  have hgerm0 := congrArg (X.germ (principalOpen_isOpen_pf X _ X.isOpen_univ p.2) x hpx).toFun hkEq
  rw [(X.germ _ x hpx).map_mul, hom_map_rpow, X.germ_res, X.germ_res, hom_map_zero] at hgerm0
  have hNsub : N = (N - k) + k := (Nat.sub_add_cancel hkLe).symm
  rw [(X.germ X.isOpen_univ x trivial).map_mul, hom_map_rpow, hom_map_zero, hNsub, rpow_add,
      (X.stalk x).toRing.mul_assoc, hgerm0, r_mul_zero]

/-- QCQS localization surjectivity. -/
private theorem qcqs_loc_surj (X : LocallyRingedSpace)
    (L : List ((X.sec (fun _ => True) X.isOpen_univ).carrier × (X.sec (fun _ => True) X.isOpen_univ).carrier))
    (hsum : listSum (X.sec (fun _ => True) X.isOpen_univ)
      (L.map (fun p => (X.sec (fun _ => True) X.isOpen_univ).mul p.1 p.2)) =
      (X.sec (fun _ => True) X.isOpen_univ).one)
    (haff : ∀ p ∈ L, ∃ U, IsAffineOpen X U ∧
      ∀ x, principalOpen X (fun _ => True) X.isOpen_univ p.2 x → U x)
    (f : (X.sec (fun _ => True) X.isOpen_univ).carrier)
    (hXf : X.isOpen (principalOpen X (fun _ => True) X.isOpen_univ f))
    (t : (X.sec (principalOpen X (fun _ => True) X.isOpen_univ f) hXf).carrier) :
    ∃ N : Nat, ∃ a : (X.sec (fun _ => True) X.isOpen_univ).carrier,
      (X.res X.isOpen_univ hXf (fun _ _ => trivial)).toFun a =
      (X.sec (principalOpen X (fun _ => True) X.isOpen_univ f) hXf).mul
        (rpow (X.sec (principalOpen X (fun _ => True) X.isOpen_univ f) hXf)
          ((X.res X.isOpen_univ hXf (fun _ _ => trivial)).toFun f) N) t := by
  let I := { p // p ∈ L }
  have hloc : ∀ p ∈ L, ∃ k : Nat,
      ∃ u : (X.sec (principalOpen X (fun _ => True) X.isOpen_univ p.2)
              (principalOpen_isOpen_pf X _ X.isOpen_univ p.2)).carrier,
      (X.res (principalOpen_isOpen_pf X _ X.isOpen_univ p.2)
             (principalOpen_isOpen_pf X _ X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul p.2 f))
             (principal_mul_sub_left X p.2 f)).toFun u =
      (X.sec _ (principalOpen_isOpen_pf X _ X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul p.2 f))).mul
        (rpow (X.sec _ (principalOpen_isOpen_pf X _ X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul p.2 f)))
          ((X.res X.isOpen_univ (principalOpen_isOpen_pf X _ X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul p.2 f))
            (fun _ _ => trivial)).toFun f) k)
        ((X.res hXf (principalOpen_isOpen_pf X _ X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul p.2 f))
          (principal_mul_sub_right X p.2 f)).toFun t) := by
    intro p hp
    rcases haff p hp with ⟨U, hUaff, hXsU⟩
    exact principal_in_affine_surj X p.2 f U hUaff hXsU
      (principalOpen_isOpen_pf X _ X.isOpen_univ p.2)
      (principalOpen_isOpen_pf X _ X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul p.2 f))
      ((X.res hXf (principalOpen_isOpen_pf X _ X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul p.2 f))
        (principal_mul_sub_right X p.2 f)).toFun t)
  have ⟨K, hK⟩ := list_max_nat _ L hloc
  let v : ∀ i : I, (X.sec (principalOpen X (fun _ => True) X.isOpen_univ i.1.2)
      (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2)).carrier := fun i =>
    let k := Classical.choose (hK i.1 i.2)
    let u := Classical.choose (Classical.choose_spec (hK i.1 i.2)).2
    (X.sec _ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2)).mul
      (rpow (X.sec _ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2))
        ((X.res X.isOpen_univ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2) (fun _ _ => trivial)).toFun f)
        (K - k)) u
  have hv : ∀ i : I, ∀ x (hx : principalOpen X (fun _ => True) X.isOpen_univ
      ((X.sec (fun _ => True) X.isOpen_univ).mul i.1.2 f) x),
      (X.germ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2) x
        (principal_mul_sub_left X i.1.2 f x hx)).toFun (v i) =
      (X.stalk x).toRing.mul
        (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun f) K)
        ((X.germ hXf x (principal_mul_sub_right X i.1.2 f x hx)).toFun t) := by
    intro i x hx
    have hspec := Classical.choose_spec (hK i.1 i.2)
    have hki : Classical.choose (hK i.1 i.2) ≤ K := hspec.1
    dsimp only [v]
    rw [(X.germ _ x (principal_mul_sub_left X i.1.2 f x hx)).map_mul, hom_map_rpow, X.germ_res]
    have huEq := congrArg (X.germ (principalOpen_isOpen_pf X _ X.isOpen_univ
      ((X.sec (fun _ => True) X.isOpen_univ).mul i.1.2 f)) x hx).toFun (Classical.choose_spec hspec.2)
    rw [X.germ_res, (X.germ _ x hx).map_mul, hom_map_rpow, X.germ_res, X.germ_res] at huEq
    rw [huEq, ← (X.stalk x).toRing.mul_assoc, ← rpow_add, Nat.sub_add_cancel hki]
  have hoverlap : ∀ i j : I, ∃ m : Nat,
      ∀ x (hxi : principalOpen X (fun _ => True) X.isOpen_univ i.1.2 x)
          (hxj : principalOpen X (fun _ => True) X.isOpen_univ j.1.2 x),
        (X.stalk x).toRing.mul
          (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun f) m)
          ((X.germ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2) x hxi).toFun (v i)) =
        (X.stalk x).toRing.mul
          (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun f) m)
          ((X.germ (principalOpen_isOpen_pf X _ X.isOpen_univ j.1.2) x hxj).toFun (v j)) := by
    intro i j
    rcases haff i.1 i.2 with ⟨U, hUaff, hXsU⟩
    let sij := (X.sec (fun _ => True) X.isOpen_univ).mul i.1.2 j.1.2
    let hXij := principalOpen_isOpen_pf X _ X.isOpen_univ sij
    let hXijf := principalOpen_isOpen_pf X _ X.isOpen_univ ((X.sec (fun _ => True) X.isOpen_univ).mul sij f)
    let diff := (X.sec _ hXij).add
      ((X.res (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2) hXij (principal_mul_sub_left X i.1.2 j.1.2)).toFun (v i))
      ((X.sec _ hXij).neg
        ((X.res (principalOpen_isOpen_pf X _ X.isOpen_univ j.1.2) hXij (principal_mul_sub_right X i.1.2 j.1.2)).toFun (v j)))
    have hdiff0 : (X.res hXij hXijf (principal_mul_sub_left X sij f)).toFun diff = (X.sec _ hXijf).zero := by
      apply lrs_sec_eq_of_germs X hXijf
      intro x hx
      rw [X.germ_res, hom_map_zero]
      dsimp only [diff]
      rw [(X.germ hXij x (principal_mul_sub_left X sij f x hx)).map_add, hom_map_neg, X.germ_res, X.germ_res]
      have hxij := principal_mul_sub_left X sij f x hx
      have hxf := principal_mul_sub_right X sij f x hx
      have hxif := principal_inter_mem X i.1.2 f x (principal_mul_sub_left X i.1.2 j.1.2 x hxij) hxf
      have hxjf := principal_inter_mem X j.1.2 f x (principal_mul_sub_right X i.1.2 j.1.2 x hxij) hxf
      rw [hv i x hxif, hv j x hxjf, (X.stalk x).toRing.add_comm, (X.stalk x).toRing.add_left_neg]
    rcases principal_in_affine_inj X sij f U hUaff
        (fun x hx => hXsU x (principal_mul_sub_left X i.1.2 j.1.2 x hx)) hXij hXijf diff hdiff0 with ⟨m, hm⟩
    refine ⟨m, fun x hxi hxj => ?_⟩
    have hxij := principal_inter_mem X i.1.2 j.1.2 x hxi hxj
    have hmGerm := congrArg (X.germ hXij x hxij).toFun hm
    rw [(X.germ hXij x hxij).map_mul, hom_map_rpow, X.germ_res, hom_map_zero] at hmGerm
    dsimp only [diff] at hmGerm
    rw [(X.germ hXij x hxij).map_add, hom_map_neg, X.germ_res, X.germ_res,
        (X.stalk x).toRing.left_distrib, r_mul_neg] at hmGerm
    exact r_eq_of_add_neg_eq_zero (X.stalk x).toRing hmGerm
  have hoverlapPair : ∀ pq ∈ L.attach.flatMap (fun i => L.attach.map (fun j => (i, j))),
      ∃ m : Nat,
        ∀ x (hxi : principalOpen X (fun _ => True) X.isOpen_univ pq.1.1.2 x)
            (hxj : principalOpen X (fun _ => True) X.isOpen_univ pq.2.1.2 x),
          (X.stalk x).toRing.mul
            (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun f) m)
            ((X.germ (principalOpen_isOpen_pf X _ X.isOpen_univ pq.1.1.2) x hxi).toFun (v pq.1)) =
          (X.stalk x).toRing.mul
            (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun f) m)
            ((X.germ (principalOpen_isOpen_pf X _ X.isOpen_univ pq.2.1.2) x hxj).toFun (v pq.2)) :=
    fun pq _ => hoverlap pq.1 pq.2
  rcases list_max_nat _ _ hoverlapPair with ⟨M, hM⟩
  let w : ∀ i : I, (X.sec (principalOpen X (fun _ => True) X.isOpen_univ i.1.2)
      (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2)).carrier := fun i =>
    (X.sec _ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2)).mul
      (rpow (X.sec _ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2))
        ((X.res X.isOpen_univ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2) (fun _ _ => trivial)).toFun f) M)
      (v i)
  have hcovX : ∀ x, True → ∃ i : I, principalOpen X (fun _ => True) X.isOpen_univ i.1.2 x := by
    intro x _
    have hsum_x : listSum (X.stalk x).toRing
        ((L.map (fun p => (X.sec (fun _ => True) X.isOpen_univ).mul p.1 p.2)).map
          (X.germ X.isOpen_univ x trivial).toFun) = (X.stalk x).toRing.one := by
      rw [← hom_map_listSum, hsum, (X.germ X.isOpen_univ x trivial).map_one]
    have hunit_sum : IsUnit (X.stalk x).toRing
        (listSum (X.stalk x).toRing
          ((L.map (fun p => (X.sec (fun _ => True) X.isOpen_univ).mul p.1 p.2)).map
            (X.germ X.isOpen_univ x trivial).toFun)) :=
      ⟨(X.stalk x).toRing.one, by rw [hsum_x, (X.stalk x).toRing.one_mul]⟩
    rcases localRing_unit_of_listSum_unit (X.stalk x) _ hunit_sum with ⟨z, hzMem, hzUnit⟩
    rcases List.mem_map.mp hzMem with ⟨prod, hprodMem, rfl⟩
    rcases List.mem_map.mp hprodMem with ⟨p, hpL, rfl⟩
    exact ⟨⟨p, hpL⟩, principal_mul_sub_right X p.1 p.2 x ⟨trivial, hzUnit⟩⟩
  have hcompat : ∀ i j : I,
      (X.res (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2)
             (X.isOpen_inter _ _ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2)
                                 (principalOpen_isOpen_pf X _ X.isOpen_univ j.1.2))
             (fun _ h => h.1)).toFun (w i) =
      (X.res (principalOpen_isOpen_pf X _ X.isOpen_univ j.1.2)
             (X.isOpen_inter _ _ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2)
                                 (principalOpen_isOpen_pf X _ X.isOpen_univ j.1.2))
             (fun _ h => h.2)).toFun (w j) := by
    intro i j
    apply lrs_sec_eq_of_germs X (X.isOpen_inter _ _ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2) (principalOpen_isOpen_pf X _ X.isOpen_univ j.1.2))
    intro x ⟨hxi, hxj⟩
    rw [X.germ_res, X.germ_res]
    dsimp only [w]
    rw [(X.germ _ x hxi).map_mul, hom_map_rpow, X.germ_res,
        (X.germ _ x hxj).map_mul, hom_map_rpow, X.germ_res]
    have hijMem : (i, j) ∈ L.attach.flatMap (fun i' => L.attach.map (fun j' => (i', j'))) :=
      List.mem_flatMap.mpr ⟨i, List.mem_attach L i, List.mem_map.mpr ⟨j, List.mem_attach L j, rfl⟩⟩
    rcases hM (i, j) hijMem with ⟨m, hmLe, hmEq⟩
    have hMsub : M = (M - m) + m := (Nat.sub_add_cancel hmLe).symm
    rw [hMsub, rpow_add, (X.stalk x).toRing.mul_assoc, (X.stalk x).toRing.mul_assoc, hmEq x hxi hxj]
  rcases X.sheaf_glue X.isOpen_univ I (fun i => principalOpen X (fun _ => True) X.isOpen_univ i.1.2)
      (fun i => principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2)
      (fun _ _ _ => trivial) hcovX w hcompat with ⟨a, ha⟩
  refine ⟨M + K, a, ?_⟩
  apply lrs_sec_eq_of_germs X hXf
  intro x hxf
  rcases hcovX x trivial with ⟨i, hxi⟩
  rw [X.germ_res, (X.germ hXf x hxf).map_mul, hom_map_rpow, X.germ_res]
  rw [← X.germ_res X.isOpen_univ (principalOpen_isOpen_pf X _ X.isOpen_univ i.1.2) (fun _ _ => trivial) x hxi a, ha i]
  dsimp only [w]
  rw [(X.germ _ x hxi).map_mul, hom_map_rpow, X.germ_res]
  have hxif := principal_inter_mem X i.1.2 f x hxi hxf
  rw [hv i x hxif, ← (X.stalk x).toRing.mul_assoc, ← rpow_add]

/-- Stacks Project Tag 01QF (Affineness Criterion): if `1 = ∑ c_i s_i` in `Γ(X, O_X)` with
    each principal open `X_{s_i}` contained in an affine open, then `canonicalSpecMap X` is
    an isomorphism of locally ringed spaces. -/
private theorem affineness_criterion (X : LocallyRingedSpace)
    (L : List ((X.sec (fun _ => True) X.isOpen_univ).carrier × (X.sec (fun _ => True) X.isOpen_univ).carrier))
    (hsum : listSum (X.sec (fun _ => True) X.isOpen_univ)
      (L.map (fun p => (X.sec (fun _ => True) X.isOpen_univ).mul p.1 p.2)) =
      (X.sec (fun _ => True) X.isOpen_univ).one)
    (haff : ∀ p ∈ L, ∃ U, IsAffineOpen X U ∧
      ∀ x, principalOpen X (fun _ => True) X.isOpen_univ p.2 x → U x) :
    IsLRSIsomorphism (canonicalSpecMap X) := by
  let A := X.sec (fun _ => True) X.isOpen_univ
  let π := canonicalSpecMap X
  have hcan : IsCanonicalSpecMap X π := canonicalSpecMap_isCanonical X
  have hchart : ∀ p ∈ L,
      ∃ (U : X.carrier → Prop) (hU : X.isOpen U) (hXsU : ∀ x, principalOpen X (fun _ => True) X.isOpen_univ p.2 x → U x)
        (R : CommRing) (φ : LRSMap (openSubspace X U hU) (Spec R)) (_ : IsLRSIsomorphism φ)
        (ψ : RingHom A R),
      (∀ (x : X.carrier) (hx : U x) (a : A.carrier),
        (X.germ X.isOpen_univ x trivial).toFun a =
        (φ.stalkMap ⟨x, hx⟩).toFun (locPrimeMk R (φ.toFun ⟨x, hx⟩) (ψ.toFun a) R.one (φ.toFun ⟨x, hx⟩).one_not_mem)) ∧
      (∀ a : A.carrier, (∃ k : Nat, R.mul (rpow R (ψ.toFun p.2) k) (ψ.toFun a) = R.zero) →
        ∃ m : Nat, A.mul (rpow A p.2 m) a = A.zero) ∧
      (∀ b : R.carrier, ∃ k : Nat, ∃ a : A.carrier,
        ψ.toFun a = R.mul (rpow R (ψ.toFun p.2) k) b) := by
    intro p hpL
    rcases haff p hpL with ⟨U, hUaff, hXsU⟩
    rcases hUaff with ⟨hU, R, φ, hφ⟩
    rcases affine_ring_correspondence X U hU R φ hφ with ⟨ψInv, hψInvInj, hψInvSurj, hψInvGerm⟩
    let ψFun : A.carrier → R.carrier := fun a =>
      Classical.choose (hψInvSurj ((X.res X.isOpen_univ hU (fun _ _ => trivial)).toFun a))
    have hψEq : ∀ a, ψInv.toFun (ψFun a) = (X.res X.isOpen_univ hU (fun _ _ => trivial)).toFun a :=
      fun a => Classical.choose_spec (hψInvSurj _)
    let ψ : RingHom A R := {
      toFun := ψFun
      map_one := hψInvInj _ _ (by rw [hψEq, (X.res _ hU _).map_one, ψInv.map_one])
      map_add := fun a b => hψInvInj _ _ (by rw [hψEq, (X.res _ hU _).map_add, ψInv.map_add, hψEq, hψEq])
      map_mul := fun a b => hψInvInj _ _ (by rw [hψEq, (X.res _ hU _).map_mul, ψInv.map_mul, hψEq, hψEq])
    }
    have hgermΨ : ∀ (x : X.carrier) (hx : U x) (a : A.carrier),
        (X.germ X.isOpen_univ x trivial).toFun a =
        (φ.stalkMap ⟨x, hx⟩).toFun (locPrimeMk R (φ.toFun ⟨x, hx⟩) (ψ.toFun a) R.one (φ.toFun ⟨x, hx⟩).one_not_mem) := by
      intro x hx a
      rw [← hψInvGerm x hx (ψ.toFun a), hψEq a, X.germ_res]
    refine ⟨U, hU, hXsU, R, φ, hφ, ψ, hgermΨ, ?_, ?_⟩
    · intro a ⟨k, hk⟩
      let hXs := principalOpen_isOpen_pf X _ X.isOpen_univ p.2
      apply qcqs_loc_inj X L hsum haff p.2 a hXs
      apply lrs_sec_eq_of_germs X hXs
      intro x hx
      rw [X.germ_res, hom_map_zero]
      have hsu : IsUnit (X.stalk x).toRing (rpow (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun p.2) k) :=
        isUnit_rpow (X.stalk x).toRing hx.2 k
      apply unit_mul_cancel (X.stalk x).toRing hsu
      rw [r_mul_zero, ← hom_map_rpow, ← (X.germ X.isOpen_univ x trivial).map_mul,
          hgermΨ x (hXsU x hx), ψ.map_mul, hom_map_rpow, hk]
      exact hom_map_zero (φ.stalkMap ⟨x, hXsU x hx⟩)
    · intro b
      let hXs := principalOpen_isOpen_pf X _ X.isOpen_univ p.2
      let t : (X.sec (principalOpen X (fun _ => True) X.isOpen_univ p.2) hXs).carrier :=
        (X.res hU hXs hXsU).toFun (ψInv.toFun b)
      rcases qcqs_loc_surj X L hsum haff p.2 hXs t with ⟨n, a, ha⟩
      let r := ψ.toFun p.2
      have hdiff0 : (X.res hU hXs hXsU).toFun
          ((X.sec U hU).add (ψInv.toFun (ψ.toFun a))
            ((X.sec U hU).neg (ψInv.toFun (R.mul (rpow R r n) b)))) =
          (X.sec _ hXs).zero := by
        apply lrs_sec_eq_of_germs X hXs
        intro x hx
        rw [X.germ_res, hom_map_zero, (X.germ hU x (hXsU x hx)).map_add, hom_map_neg,
            hψEq a, X.germ_res, ← X.germ_res X.isOpen_univ hXs (fun _ _ => trivial) x hx a, ha,
            (X.germ hXs x hx).map_mul, hom_map_rpow, X.germ_res]
        dsimp only [t]
        rw [X.germ_res, ψInv.map_mul, hom_map_rpow, (X.germ hU x (hXsU x hx)).map_mul, hom_map_rpow,
            hψEq p.2, X.germ_res, (X.stalk x).toRing.add_comm, (X.stalk x).toRing.add_left_neg]
      have hEqXs : principalOpen X U hU (ψInv.toFun r) =
          principalOpen X (fun _ => True) X.isOpen_univ p.2 := by
        funext x; apply propext; constructor
        · rintro ⟨hxU, hu⟩; refine ⟨trivial, ?_⟩; rw [hψEq p.2, X.germ_res] at hu; exact hu
        · intro hx; refine ⟨hXsU x hx, ?_⟩; rw [hψEq p.2, X.germ_res]; exact hx.2
      have hUs : X.isOpen (principalOpen X U hU (ψInv.toFun r)) := hEqXs.symm ▸ hXs
      have hdiff0' : (X.res hU hUs (fun _ h => h.1)).toFun
          ((X.sec U hU).add (ψInv.toFun (ψ.toFun a))
            ((X.sec U hU).neg (ψInv.toFun (R.mul (rpow R r n) b)))) =
          (X.sec _ hUs).zero := by
        apply lrs_sec_eq_of_germs X hUs
        intro x hx
        have hx' : principalOpen X (fun _ => True) X.isOpen_univ p.2 x := hEqXs ▸ hx
        rw [X.germ_res, hom_map_zero, ← X.germ_res hU hXs hXsU x hx', hdiff0, hom_map_zero]
      rcases affine_loc_inj X U hU ⟨hU, R, φ, hφ⟩ (ψInv.toFun r) _ hUs hdiff0' with ⟨m, hm⟩
      rw [← hom_map_rpow ψInv r m, ← hom_map_neg ψInv, ← ψInv.map_add, ← ψInv.map_mul] at hm
      have hR0 : R.mul (rpow R r m) (R.add (ψ.toFun a) (R.neg (R.mul (rpow R r n) b))) = R.zero :=
        hψInvInj _ _ (by rw [hm, hom_map_zero])
      rw [R.left_distrib, r_mul_neg] at hR0
      have hEqR := r_eq_of_add_neg_eq_zero R hR0
      rw [← R.mul_assoc, ← rpow_add] at hEqR
      refine ⟨m + n, A.mul (rpow A p.2 m) a, ?_⟩
      rw [ψ.map_mul, hom_map_rpow]
      exact hEqR
  have hpi_unit : ∀ (x : X.carrier) (a : A.carrier),
      ¬ (π.toFun x).toIdeal.mem a → IsUnit (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun a) :=
    fun x a h => Classical.not_not.mp h
  have hpi_mem : ∀ (U : X.carrier → Prop) (hU : X.isOpen U) (R : CommRing)
      (φ : LRSMap (openSubspace X U hU) (Spec R)) (_ : IsLRSIsomorphism φ)
      (ψ : RingHom A R)
      (_ : ∀ (x : X.carrier) (hx : U x) (a : A.carrier),
        (X.germ X.isOpen_univ x trivial).toFun a =
        (φ.stalkMap ⟨x, hx⟩).toFun (locPrimeMk R (φ.toFun ⟨x, hx⟩) (ψ.toFun a) R.one (φ.toFun ⟨x, hx⟩).one_not_mem))
      (x : X.carrier) (hx : U x) (a : A.carrier),
      (π.toFun x).toIdeal.mem a ↔ (φ.toFun ⟨x, hx⟩).toIdeal.mem (ψ.toFun a) := by
    intro U hU R φ _ ψ hgermΨ x hx a
    constructor
    · intro ha
      by_contra hnot
      apply ha
      rw [hgermΨ x hx a]
      apply hom_map_isUnit (φ.stalkMap ⟨x, hx⟩)
      refine ⟨locPrimeMk R (φ.toFun ⟨x, hx⟩) R.one (ψ.toFun a) hnot,
              @Quotient.sound _ (locPrimeSetoid R (φ.toFun ⟨x, hx⟩)) _ _ ⟨R.one, (φ.toFun ⟨x, hx⟩).one_not_mem, ?_⟩⟩
      show R.mul R.one (R.mul R.one (R.mul (ψ.toFun a) R.one)) =
           R.mul R.one (R.mul (R.mul R.one (ψ.toFun a)) R.one)
      rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul, r_mul_one]
    · intro hmem hu
      rw [hgermΨ x hx a] at hu
      rcases φ.stalkMap_local ⟨x, hx⟩ _ hu with ⟨z, hz⟩
      refine Quotient.inductionOn z (fun pair hmul => ?_) hz
      rcases @Quotient.exact _ (locPrimeSetoid R (φ.toFun ⟨x, hx⟩)) _ _ hmul with ⟨u, hu', heq⟩
      dsimp only at heq
      rw [R.one_mul, r_mul_one] at heq
      have h1 : (φ.toFun ⟨x, hx⟩).toIdeal.mem (R.mul u (R.mul R.one pair.2.1)) := by
        rw [← heq]
        apply (φ.toFun ⟨x, hx⟩).toIdeal.mul_mem u
        rw [R.mul_comm]
        exact (φ.toFun ⟨x, hx⟩).toIdeal.mul_mem pair.1 hmem
      rw [R.one_mul] at h1
      exact prime_mul_not_mem R (φ.toFun ⟨x, hx⟩) hu' pair.2.2 h1
  have hcovSpec : ∀ q : PrimeIdeal A, ∃ p ∈ L, ¬ q.toIdeal.mem p.2 := by
    intro q
    by_contra hall
    have h0 : q.toIdeal.mem (listSum A (L.map (fun p => A.mul p.1 p.2))) := by
      apply ideal_listSum_mem
      intro z hz
      rcases List.mem_map.mp hz with ⟨p, hpL, rfl⟩
      have hpq : q.toIdeal.mem p.2 := by
        by_contra hnot; exact hall ⟨p, hpL, hnot⟩
      exact q.toIdeal.mul_mem p.1 hpq
    rw [hsum] at h0
    exact q.one_not_mem h0
  have hinj : ∀ x₁ x₂, π.toFun x₁ = π.toFun x₂ → x₁ = x₂ := by
    intro x₁ x₂ hEq
    rcases hcovSpec (π.toFun x₁) with ⟨p, hpL, hsp⟩
    rcases hchart p hpL with ⟨U, hU, hXsU, R, φ, hφ, ψ, hgermΨ, _, hB⟩
    have hsp2 : ¬ (π.toFun x₂).toIdeal.mem p.2 := by rw [← hEq]; exact hsp
    have hx₁ : U x₁ := hXsU x₁ ⟨trivial, hpi_unit x₁ p.2 hsp⟩
    have hx₂ : U x₂ := hXsU x₂ ⟨trivial, hpi_unit x₂ p.2 hsp2⟩
    have hrNot1 : ¬ (φ.toFun ⟨x₁, hx₁⟩).toIdeal.mem (ψ.toFun p.2) :=
      fun h => hsp ((hpi_mem U hU R φ hφ ψ hgermΨ x₁ hx₁ p.2).mpr h)
    have hrNot2 : ¬ (φ.toFun ⟨x₂, hx₂⟩).toIdeal.mem (ψ.toFun p.2) :=
      fun h => hsp2 ((hpi_mem U hU R φ hφ ψ hgermΨ x₂ hx₂ p.2).mpr h)
    have hφEq : φ.toFun ⟨x₁, hx₁⟩ = φ.toFun ⟨x₂, hx₂⟩ := by
      have hmem : ∀ b, (φ.toFun ⟨x₁, hx₁⟩).toIdeal.mem b ↔ (φ.toFun ⟨x₂, hx₂⟩).toIdeal.mem b := by
        intro b
        rcases hB b with ⟨k, a, hab⟩
        have h1 : (φ.toFun ⟨x₁, hx₁⟩).toIdeal.mem b ↔ (π.toFun x₁).toIdeal.mem a := by
          rw [hpi_mem U hU R φ hφ ψ hgermΨ x₁ hx₁ a, hab]
          constructor
          · intro hb; exact (φ.toFun ⟨x₁, hx₁⟩).toIdeal.mul_mem _ hb
          · intro hrb
            rcases (φ.toFun ⟨x₁, hx₁⟩).mul_mem_or hrb with hpow | hb
            · exact False.elim (rpow_not_mem R (φ.toFun ⟨x₁, hx₁⟩) hrNot1 k hpow)
            · exact hb
        have h2 : (φ.toFun ⟨x₂, hx₂⟩).toIdeal.mem b ↔ (π.toFun x₂).toIdeal.mem a := by
          rw [hpi_mem U hU R φ hφ ψ hgermΨ x₂ hx₂ a, hab]
          constructor
          · intro hb; exact (φ.toFun ⟨x₂, hx₂⟩).toIdeal.mul_mem _ hb
          · intro hrb
            rcases (φ.toFun ⟨x₂, hx₂⟩).mul_mem_or hrb with hpow | hb
            · exact False.elim (rpow_not_mem R (φ.toFun ⟨x₂, hx₂⟩) hrNot2 k hpow)
            · exact hb
        rw [h1, h2, hEq]
      cases p1 : φ.toFun ⟨x₁, hx₁⟩ with
      | mk i1 o1 m1 =>
        cases p2 : φ.toFun ⟨x₂, hx₂⟩ with
        | mk i2 o2 m2 =>
          cases i1 with
          | mk mem1 z1 a1 mm1 =>
            cases i2 with
            | mk mem2 z2 a2 mm2 =>
              have hEqMem : mem1 = mem2 := funext fun b => propext (by
                have hm := hmem b; rw [p1, p2] at hm; exact hm)
              subst hEqMem; rfl
    have hsubEq := hφ.1 ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hφEq
    exact congrArg Subtype.val hsubEq
  have hsurj : ∀ q : PrimeIdeal A, ∃ x, π.toFun x = q := by
    intro q
    rcases hcovSpec q with ⟨p, hpL, hsp⟩
    rcases hchart p hpL with ⟨U, hU, _, R, φ, hφ, ψ, hgermΨ, hA, hB⟩
    let r := ψ.toFun p.2
    have huniq : ∀ b k₁ a₁ k₂ a₂,
        ψ.toFun a₁ = R.mul (rpow R r k₁) b → ψ.toFun a₂ = R.mul (rpow R r k₂) b →
        (q.toIdeal.mem a₁ ↔ q.toIdeal.mem a₂) := by
      intro b k₁ a₁ k₂ a₂ h1 h2
      have hψeq : ψ.toFun (A.add (A.mul (rpow A p.2 k₂) a₁) (A.neg (A.mul (rpow A p.2 k₁) a₂))) = R.zero := by
        rw [ψ.map_add, hom_map_neg, ψ.map_mul, ψ.map_mul, hom_map_rpow, hom_map_rpow, h1, h2,
            ← R.mul_assoc, ← R.mul_assoc, ← rpow_add, ← rpow_add, Nat.add_comm k₂ k₁,
            R.add_comm, R.add_left_neg]
      rcases hA _ ⟨0, by rw [hψeq, r_mul_zero]⟩ with ⟨m, hm⟩
      have hmem0 : q.toIdeal.mem (A.mul (rpow A p.2 m) (A.add (A.mul (rpow A p.2 k₂) a₁)
          (A.neg (A.mul (rpow A p.2 k₁) a₂)))) := by
        rw [hm]; exact q.toIdeal.zero_mem
      rcases q.mul_mem_or hmem0 with hpow | hdiff
      · exact False.elim (rpow_not_mem A q hsp m hpow)
      · constructor
        · intro ha₁
          have h1' : q.toIdeal.mem (A.mul (rpow A p.2 k₂) a₁) := q.toIdeal.mul_mem _ ha₁
          have h2' : q.toIdeal.mem (A.neg (A.mul (rpow A p.2 k₁) a₂)) := by
            have := q.toIdeal.add_mem hdiff (ideal_neg_mem A q.toIdeal h1')
            rw [A.add_comm (A.mul (rpow A p.2 k₂) a₁), A.add_assoc, A.add_comm (A.mul _ a₁),
                A.add_left_neg, r_add_zero] at this
            exact this
          have h3' : q.toIdeal.mem (A.mul (rpow A p.2 k₁) a₂) := by
            have := ideal_neg_mem A q.toIdeal h2'
            rw [r_neg_neg] at this; exact this
          rcases q.mul_mem_or h3' with hpk | ha₂
          · exact False.elim (rpow_not_mem A q hsp k₁ hpk)
          · exact ha₂
        · intro ha₂
          have h2' : q.toIdeal.mem (A.mul (rpow A p.2 k₁) a₂) := q.toIdeal.mul_mem _ ha₂
          have h1' : q.toIdeal.mem (A.mul (rpow A p.2 k₂) a₁) := by
            have := q.toIdeal.add_mem hdiff h2'
            rw [A.add_assoc, A.add_left_neg, r_add_zero] at this
            exact this
          rcases q.mul_mem_or h1' with hpk | ha₁
          · exact False.elim (rpow_not_mem A q hsp k₂ hpk)
          · exact ha₁
    let qR : PrimeIdeal R := {
      toIdeal := {
        mem := fun b => ∃ k : Nat, ∃ a : A.carrier, q.toIdeal.mem a ∧ ψ.toFun a = R.mul (rpow R r k) b
        zero_mem := ⟨0, A.zero, q.toIdeal.zero_mem, by rw [hom_map_zero, r_mul_zero]⟩
        add_mem := fun {b₁ b₂} h₁ h₂ => by
          rcases h₁ with ⟨k₁, a₁, ha₁, h1⟩
          rcases h₂ with ⟨k₂, a₂, ha₂, h2⟩
          exact ⟨k₁ + k₂, A.add (A.mul (rpow A p.2 k₂) a₁) (A.mul (rpow A p.2 k₁) a₂),
           q.toIdeal.add_mem (q.toIdeal.mul_mem _ ha₁) (q.toIdeal.mul_mem _ ha₂), by
            rw [ψ.map_add, ψ.map_mul, ψ.map_mul, hom_map_rpow, hom_map_rpow, h1, h2,
                ← R.mul_assoc, ← R.mul_assoc, ← rpow_add, ← rpow_add, Nat.add_comm k₂ k₁, R.left_distrib]⟩
        mul_mem := fun c {b} h => by
          rcases h with ⟨k, a, ha, hb⟩
          rcases hB c with ⟨kc, ac, hc⟩
          exact ⟨kc + k, A.mul ac a, q.toIdeal.mul_mem ac ha, by
            rw [ψ.map_mul, hc, hb, rpow_add, R.mul_assoc, r_mul_lc _ c, ← R.mul_assoc]⟩
      }
      one_not_mem := fun h => by
        rcases h with ⟨k, a, ha, h1⟩
        have h2 : ψ.toFun (rpow A p.2 k) = R.mul (rpow R r k) R.one := by rw [hom_map_rpow, r_mul_one]
        have hsk : q.toIdeal.mem (rpow A p.2 k) := (huniq R.one k a k (rpow A p.2 k) h1 h2).mp ha
        exact rpow_not_mem A q hsp k hsk
      mul_mem_or := fun {b₁ b₂} h => by
        rcases h with ⟨k, a, ha, hab⟩
        rcases hB b₁ with ⟨k₁, a₁, h1⟩
        rcases hB b₂ with ⟨k₂, a₂, h2⟩
        have hprod : ψ.toFun (A.mul a₁ a₂) = R.mul (rpow R r (k₁ + k₂)) (R.mul b₁ b₂) := by
          rw [ψ.map_mul, h1, h2, rpow_add, R.mul_assoc, r_mul_lc _ b₁, ← R.mul_assoc]
        have ha12 : q.toIdeal.mem (A.mul a₁ a₂) := (huniq (R.mul b₁ b₂) k a (k₁ + k₂) (A.mul a₁ a₂) hab hprod).mp ha
        rcases q.mul_mem_or ha12 with hq1 | hq2
        · exact Or.inl ⟨k₁, a₁, hq1, h1⟩
        · exact Or.inr ⟨k₂, a₂, hq2, h2⟩
    }
    rcases hφ.2.1 qR with ⟨⟨x, hx⟩, hφx⟩
    refine ⟨x, ?_⟩
    have hmem : ∀ a, (π.toFun x).toIdeal.mem a ↔ q.toIdeal.mem a := by
      intro a
      rw [hpi_mem U hU R φ hφ ψ hgermΨ x hx a, hφx]
      constructor
      · rintro ⟨k, a', ha', heq⟩
        exact (huniq (ψ.toFun a) k a' 0 a heq (by show ψ.toFun a = R.mul R.one (ψ.toFun a); rw [R.one_mul])).mp ha'
      · intro ha
        exact ⟨0, a, ha, by show ψ.toFun a = R.mul R.one (ψ.toFun a); rw [R.one_mul]⟩
    cases p1 : π.toFun x with
    | mk i1 o1 m1 =>
      cases p2 : q with
      | mk i2 o2 m2 =>
        cases i1 with
        | mk mem1 z1 a1 mm1 =>
          cases i2 with
          | mk mem2 z2 a2 mm2 =>
            have hEqMem : mem1 = mem2 := funext fun a => propext (by
              have hm := hmem a; rw [p1, p2] at hm; exact hm)
            subst hEqMem; rfl
  have hopen : ∀ W, X.isOpen W → (Spec A).isOpen (fun y => ∃ x, W x ∧ π.toFun x = y) := by
    intro W hW y ⟨x, hxW, hxy⟩
    rcases hcovSpec y with ⟨p, hpL, hsp⟩
    rcases hchart p hpL with ⟨U, hU, hXsU, R, φ, hφ, ψ, hgermΨ, _, hB⟩
    have hspx : ¬ (π.toFun x).toIdeal.mem p.2 := by rw [hxy]; exact hsp
    have hxXs : principalOpen X (fun _ => True) X.isOpen_univ p.2 x := ⟨trivial, hpi_unit x p.2 hspx⟩
    have hxU : U x := hXsU x hxXs
    let WU : { z : X.carrier // U z } → Prop := fun z => W z.1 ∧ principalOpen X (fun _ => True) X.isOpen_univ p.2 z.1
    have hWU : (openSubspace X U hU).isOpen WU := by
      have hEq : (fun z : X.carrier => ∃ hz : U z, WU ⟨z, hz⟩) =
          (fun z => W z ∧ principalOpen X (fun _ => True) X.isOpen_univ p.2 z) := by
        funext z; apply propext; constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨hXsU z h2, h1, h2⟩
      show X.isOpen (fun z => ∃ hz : U z, WU ⟨z, hz⟩)
      rw [hEq]
      exact X.isOpen_inter W _ hW (principalOpen_isOpen_pf X _ X.isOpen_univ p.2)
    have hφOpen := hφ.2.2.1 WU hWU
    rcases hφOpen (φ.toFun ⟨x, hxU⟩) ⟨⟨x, hxU⟩, ⟨hxW, hxXs⟩, rfl⟩ with ⟨b, hb, hsub⟩
    rcases hB b with ⟨k, a, hab⟩
    let g := A.mul p.2 a
    have hgy : ¬ y.toIdeal.mem g := by
      rw [← hxy]
      apply prime_mul_not_mem A (π.toFun x) hspx
      intro ha
      have hrb : (φ.toFun ⟨x, hxU⟩).toIdeal.mem (R.mul (rpow R (ψ.toFun p.2) k) b) := by
        rw [← hab]; exact (hpi_mem U hU R φ hφ ψ hgermΨ x hxU a).mp ha
      rcases (φ.toFun ⟨x, hxU⟩).mul_mem_or hrb with hpow | hbmem
      · have hrnot : ¬ (φ.toFun ⟨x, hxU⟩).toIdeal.mem (ψ.toFun p.2) :=
          fun h => hspx ((hpi_mem U hU R φ hφ ψ hgermΨ x hxU p.2).mpr h)
        exact rpow_not_mem R (φ.toFun ⟨x, hxU⟩) hrnot k hpow
      · exact hb hbmem
    refine ⟨g, hgy, fun q hqg => ?_⟩
    rcases hsurj q with ⟨x', hx'q⟩
    have hqs : ¬ q.toIdeal.mem p.2 := fun h => hqg (by
      show q.toIdeal.mem (A.mul p.2 a); rw [A.mul_comm]; exact q.toIdeal.mul_mem a h)
    have hqa : ¬ q.toIdeal.mem a := fun h => hqg (q.toIdeal.mul_mem p.2 h)
    have hqsx' : ¬ (π.toFun x').toIdeal.mem p.2 := by rw [hx'q]; exact hqs
    have hx'Xs : principalOpen X (fun _ => True) X.isOpen_univ p.2 x' := ⟨trivial, hpi_unit x' p.2 hqsx'⟩
    have hx'U : U x' := hXsU x' hx'Xs
    have hbNot : ¬ (φ.toFun ⟨x', hx'U⟩).toIdeal.mem b := by
      intro hbmem
      apply hqa
      rw [← hx'q, hpi_mem U hU R φ hφ ψ hgermΨ x' hx'U a, hab]
      exact (φ.toFun ⟨x', hx'U⟩).toIdeal.mul_mem _ hbmem
    rcases hsub (φ.toFun ⟨x', hx'U⟩) hbNot with ⟨⟨z, hzU⟩, ⟨hzW, _⟩, hzEq⟩
    have hzx' : z = x' := congrArg Subtype.val (hφ.1 ⟨z, hzU⟩ ⟨x', hx'U⟩ hzEq)
    exact ⟨x', hzx' ▸ hzW, hx'q⟩
  have hstalk : ∀ x,
      (∀ a b, (π.stalkMap x).toFun a = (π.stalkMap x).toFun b → a = b) ∧
      (∀ b, ∃ a, (π.stalkMap x).toFun a = b) := by
    intro x
    rcases hcovSpec (π.toFun x) with ⟨p, hpL, hsp⟩
    rcases hchart p hpL with ⟨U, hU, hXsU, R, φ, hφ, ψ, hgermΨ, hA, hB⟩
    have hxU : U x := hXsU x ⟨trivial, hpi_unit x p.2 hsp⟩
    have hfrac : ∀ (a t : A.carrier) (ht : ¬ (π.toFun x).toIdeal.mem t),
        (π.stalkMap x).toFun (locPrimeMk A (π.toFun x) a t ht) =
        (φ.stalkMap ⟨x, hxU⟩).toFun
          (locPrimeMk R (φ.toFun ⟨x, hxU⟩) (ψ.toFun a) (ψ.toFun t)
            (fun h => ht ((hpi_mem U hU R φ hφ ψ hgermΨ x hxU t).mpr h))) := by
      intro a t ht
      have htR : ¬ (φ.toFun ⟨x, hxU⟩).toIdeal.mem (ψ.toFun t) :=
        fun h => ht ((hpi_mem U hU R φ hφ ψ hgermΨ x hxU t).mpr h)
      have htUnit : IsUnit (X.stalk x).toRing ((X.germ X.isOpen_univ x trivial).toFun t) :=
        hpi_unit x t ht
      apply unit_mul_cancel (X.stalk x).toRing htUnit
      have hL : (X.stalk x).toRing.mul ((X.germ X.isOpen_univ x trivial).toFun t)
          ((π.stalkMap x).toFun (locPrimeMk A (π.toFun x) a t ht)) =
          (X.germ X.isOpen_univ x trivial).toFun a := by
        rw [← hcan x t]
        have hmul := (π.stalkMap x).map_mul
          (locPrimeMk A (π.toFun x) t A.one (π.toFun x).one_not_mem)
          (locPrimeMk A (π.toFun x) a t ht)
        have hq : (locAtPrime A (π.toFun x)).toRing.mul
            (locPrimeMk A (π.toFun x) t A.one (π.toFun x).one_not_mem)
            (locPrimeMk A (π.toFun x) a t ht) =
            locPrimeMk A (π.toFun x) a A.one (π.toFun x).one_not_mem :=
          @Quotient.sound _ (locPrimeSetoid A (π.toFun x)) _ _ ⟨A.one, (π.toFun x).one_not_mem, by
            show A.mul A.one (A.mul A.one (A.mul t a)) = A.mul A.one (A.mul (A.mul A.one t) a)
            rw [A.one_mul, A.one_mul, A.one_mul, A.one_mul]⟩
        exact hmul.symm.trans ((congrArg (π.stalkMap x).toFun hq).trans (hcan x a))
      have hR : (X.stalk x).toRing.mul ((X.germ X.isOpen_univ x trivial).toFun t)
          ((φ.stalkMap ⟨x, hxU⟩).toFun (locPrimeMk R (φ.toFun ⟨x, hxU⟩) (ψ.toFun a) (ψ.toFun t) htR)) =
          (X.germ X.isOpen_univ x trivial).toFun a := by
        rw [hgermΨ x hxU t]
        have hmul := (φ.stalkMap ⟨x, hxU⟩).map_mul
          (locPrimeMk R (φ.toFun ⟨x, hxU⟩) (ψ.toFun t) R.one (φ.toFun ⟨x, hxU⟩).one_not_mem)
          (locPrimeMk R (φ.toFun ⟨x, hxU⟩) (ψ.toFun a) (ψ.toFun t) htR)
        have hq : (locAtPrime R (φ.toFun ⟨x, hxU⟩)).toRing.mul
            (locPrimeMk R (φ.toFun ⟨x, hxU⟩) (ψ.toFun t) R.one (φ.toFun ⟨x, hxU⟩).one_not_mem)
            (locPrimeMk R (φ.toFun ⟨x, hxU⟩) (ψ.toFun a) (ψ.toFun t) htR) =
            locPrimeMk R (φ.toFun ⟨x, hxU⟩) (ψ.toFun a) R.one (φ.toFun ⟨x, hxU⟩).one_not_mem :=
          @Quotient.sound _ (locPrimeSetoid R (φ.toFun ⟨x, hxU⟩)) _ _ ⟨R.one, (φ.toFun ⟨x, hxU⟩).one_not_mem, by
            show R.mul R.one (R.mul R.one (R.mul (ψ.toFun t) (ψ.toFun a))) =
                 R.mul R.one (R.mul (R.mul R.one (ψ.toFun t)) (ψ.toFun a))
            rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul]⟩
        exact hmul.symm.trans ((congrArg (φ.stalkMap ⟨x, hxU⟩).toFun hq).trans (hgermΨ x hxU a).symm)
      rw [hL, hR]
    constructor
    · intro q₁ q₂ hEq
      refine Quotient.inductionOn q₁ (fun p1 => Quotient.inductionOn q₂ (fun p2 h => ?_)) hEq
      have h1 : (φ.stalkMap ⟨x, hxU⟩).toFun
            (locPrimeMk R (φ.toFun ⟨x, hxU⟩) (ψ.toFun p1.1) (ψ.toFun p1.2.1)
              (fun hm => p1.2.2 ((hpi_mem U hU R φ hφ ψ hgermΨ x hxU p1.2.1).mpr hm))) =
          (φ.stalkMap ⟨x, hxU⟩).toFun
            (locPrimeMk R (φ.toFun ⟨x, hxU⟩) (ψ.toFun p2.1) (ψ.toFun p2.2.1)
              (fun hm => p2.2.2 ((hpi_mem U hU R φ hφ ψ hgermΨ x hxU p2.2.1).mpr hm))) := by
        rw [← hfrac p1.1 p1.2.1 p1.2.2, ← hfrac p2.1 p2.2.1 p2.2.2]
        exact h
      have h2 := (hφ.2.2.2.2 ⟨x, hxU⟩).1 _ _ h1
      rcases @Quotient.exact _ (locPrimeSetoid R (φ.toFun ⟨x, hxU⟩)) _ _ h2 with ⟨v, hv, hmul⟩
      rcases hB v with ⟨k, u, hu⟩
      have huNot : ¬ (π.toFun x).toIdeal.mem u := by
        intro humem
        have hrv : (φ.toFun ⟨x, hxU⟩).toIdeal.mem (R.mul (rpow R (ψ.toFun p.2) k) v) := by
          rw [← hu]; exact (hpi_mem U hU R φ hφ ψ hgermΨ x hxU u).mp humem
        rcases (φ.toFun ⟨x, hxU⟩).mul_mem_or hrv with hpow | hvmem
        · have hrnot : ¬ (φ.toFun ⟨x, hxU⟩).toIdeal.mem (ψ.toFun p.2) :=
            fun h' => hsp ((hpi_mem U hU R φ hφ ψ hgermΨ x hxU p.2).mpr h')
          exact rpow_not_mem R (φ.toFun ⟨x, hxU⟩) hrnot k hpow
        · exact hv hvmem
      let a1 : A.carrier := p1.1
      let t1 : A.carrier := p1.2.1
      let a2 : A.carrier := p2.1
      let t2 : A.carrier := p2.2.1
      have hψ0 : ψ.toFun (A.mul u (A.add (A.mul t2 a1) (A.neg (A.mul t1 a2)))) = R.zero := by
        rw [ψ.map_mul, ψ.map_add, hom_map_neg, ψ.map_mul, ψ.map_mul, hu, R.mul_assoc,
            R.left_distrib, r_mul_neg]
        have hmul' : R.mul v (R.mul (ψ.toFun t2) (ψ.toFun a1)) = R.mul v (R.mul (ψ.toFun t1) (ψ.toFun a2)) := hmul
        rw [hmul', R.add_comm, R.add_left_neg, r_mul_zero]
      rcases hA _ ⟨0, by rw [hψ0, r_mul_zero]⟩ with ⟨m, hm⟩
      have hsmu : ¬ (π.toFun x).toIdeal.mem (A.mul (rpow A p.2 m) u) :=
        prime_mul_not_mem A (π.toFun x) (rpow_not_mem A (π.toFun x) hsp m) huNot
      refine @Quotient.sound _ (locPrimeSetoid A (π.toFun x)) _ _ ⟨A.mul (rpow A p.2 m) u, hsmu, ?_⟩
      rw [← A.mul_assoc, A.left_distrib, r_mul_neg] at hm
      exact r_eq_of_add_neg_eq_zero A hm
    · intro z
      rcases (hφ.2.2.2.2 ⟨x, hxU⟩).2 z with ⟨q, hq⟩
      refine Quotient.inductionOn q (fun pair hpz => ?_) hq
      rcases hB pair.1 with ⟨k₁, a, ha⟩
      rcases hB pair.2.1 with ⟨k₂, t, ht⟩
      have hrNot : ¬ (φ.toFun ⟨x, hxU⟩).toIdeal.mem (ψ.toFun p.2) :=
        fun h => hsp ((hpi_mem U hU R φ hφ ψ hgermΨ x hxU p.2).mpr h)
      have htNot : ¬ (π.toFun x).toIdeal.mem t := by
        intro htmem
        have hrt : (φ.toFun ⟨x, hxU⟩).toIdeal.mem (R.mul (rpow R (ψ.toFun p.2) k₂) pair.2.1) := by
          rw [← ht]; exact (hpi_mem U hU R φ hφ ψ hgermΨ x hxU t).mp htmem
        rcases (φ.toFun ⟨x, hxU⟩).mul_mem_or hrt with hpow | hvmem
        · exact rpow_not_mem R (φ.toFun ⟨x, hxU⟩) hrNot k₂ hpow
        · exact pair.2.2 hvmem
      have hdenNot : ¬ (π.toFun x).toIdeal.mem (A.mul (rpow A p.2 k₁) t) :=
        prime_mul_not_mem A (π.toFun x) (rpow_not_mem A (π.toFun x) hsp k₁) htNot
      refine ⟨locPrimeMk A (π.toFun x) (A.mul (rpow A p.2 k₂) a) (A.mul (rpow A p.2 k₁) t) hdenNot, ?_⟩
      rw [hfrac _ _ hdenNot, ← hpz]
      congr 1
      refine @Quotient.sound _ (locPrimeSetoid R (φ.toFun ⟨x, hxU⟩)) _ _ ⟨R.one, (φ.toFun ⟨x, hxU⟩).one_not_mem, ?_⟩
      show R.mul R.one (R.mul pair.2.1 (ψ.toFun (A.mul (rpow A p.2 k₂) a))) =
           R.mul R.one (R.mul (ψ.toFun (A.mul (rpow A p.2 k₁) t)) pair.1)
      rw [R.one_mul, R.one_mul, ψ.map_mul, ψ.map_mul, hom_map_rpow, hom_map_rpow, ha, ht]
      -- Goal: pair.2.1 * (r^k2 * (r^k1 * pair.1)) = (r^k1 * (r^k2 * pair.2.1)) * pair.1
      rw [← R.mul_assoc, ← R.mul_assoc, ← R.mul_assoc, R.mul_comm pair.2.1 (rpow R (ψ.toFun p.2) k₂),
          R.mul_assoc (rpow R (ψ.toFun p.2) k₂) pair.2.1,
          R.mul_comm pair.2.1 (rpow R (ψ.toFun p.2) k₁),
          ← R.mul_assoc (rpow R (ψ.toFun p.2) k₂),
          R.mul_comm (rpow R (ψ.toFun p.2) k₂) (rpow R (ψ.toFun p.2) k₁)]
  exact ⟨hinj, hsurj, hopen, homeo_stalkBij_implies_secBij π hinj hsurj hopen hstalk, hstalk⟩

/-! ## Part 6: Quasi-Coherent Ideal Sheaves, Adjunction Lemmas, and Main Theorem -/

private theorem rmod_smul_zero {R : CommRing} (M : RMod R) (r : R.carrier) :
    M.smul r M.zero = M.zero := by
  have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
    rw [← M.smul_add, M.zero_add]
  have h1 := congrArg (fun z => M.add (M.neg (M.smul r M.zero)) z) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h1
  exact h1

private theorem rmod_zero_smul {R : CommRing} (M : RMod R) (m : M.carrier) :
    M.smul R.zero m = M.zero := by
  have h : M.add (M.smul R.zero m) (M.smul R.zero m) = M.smul R.zero m := by
    rw [← M.add_smul, R.zero_add]
  have h1 := congrArg (fun z => M.add (M.neg (M.smul R.zero m)) z) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h1
  exact h1

private theorem rmod_hom_map_zero {R : CommRing} {M N : RMod R} (f : RModHom M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = f.toFun M.zero := by
    rw [← f.map_add, M.zero_add]
  have h1 := congrArg (fun z => N.add (N.neg (f.toFun M.zero)) z) h
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h1
  exact h1

private theorem genIdeal_map {R S : CommRing} (φ : RingHom R S) (P : R.carrier → Prop)
    (Q : S.carrier → Prop) (hPQ : ∀ a, P a → Q (φ.toFun a))
    {x : R.carrier} (hx : (genIdeal R P).mem x) :
    (genIdeal S Q).mem (φ.toFun x) := by
  rcases hx with ⟨L, hL, rfl⟩
  refine ⟨L.map (fun p => (φ.toFun p.1, φ.toFun p.2)), ?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hPQ q.2 (hL q hq)
  · rw [hom_map_listSum]
    congr 1
    clear hL
    induction L with
    | nil => rfl
    | cons a t ih =>
      show φ.toFun (R.mul a.1 a.2) :: _ = S.mul (φ.toFun a.1) (φ.toFun a.2) :: _
      rw [φ.map_mul, ih]

/-- The reduced ideal sheaf `I_{X \ U}` of sections whose germs are non-units outside `U`. -/
private def reducedIdealSheaf (X : LocallyRingedSpace) (U : X.carrier → Prop) : QCoh X :=
  let Mem (W : X.carrier → Prop) (hW : X.isOpen W) (t : (X.sec W hW).carrier) : Prop :=
    ∀ x (hx : W x), ¬ U x → ¬ IsUnit (X.stalk x).toRing ((X.germ hW x hx).toFun t)
  let F : OModule X := {
    sec := fun W hW => {
      carrier := { t : (X.sec W hW).carrier // Mem W hW t }
      zero := ⟨(X.sec W hW).zero, fun x hx _ ⟨y, hy⟩ => by
        rw [hom_map_zero, r_zero_mul] at hy
        exact (X.stalk x).nontrivial hy.symm⟩
      add := fun t₁ t₂ => ⟨(X.sec W hW).add t₁.1 t₂.1, fun x hx hnotU hunit => by
        rw [(X.germ hW x hx).map_add] at hunit
        rcases (X.stalk x).isLocal _ _ hunit with h1 | h2
        · exact t₁.2 x hx hnotU h1
        · exact t₂.2 x hx hnotU h2⟩
      neg := fun t => ⟨(X.sec W hW).neg t.1, fun x hx hnotU ⟨y, hy⟩ => by
        rw [hom_map_neg, r_neg_mul] at hy
        apply t.2 x hx hnotU
        refine ⟨(X.stalk x).toRing.neg y, ?_⟩
        rw [r_mul_neg]; exact hy⟩
      smul := fun r t => ⟨(X.sec W hW).mul r t.1, fun x hx hnotU ⟨y, hy⟩ => by
        rw [(X.germ hW x hx).map_mul, (X.stalk x).toRing.mul_comm ((X.germ hW x hx).toFun r)] at hy
        apply t.2 x hx hnotU
        refine ⟨(X.stalk x).toRing.mul ((X.germ hW x hx).toFun r) y, ?_⟩
        rw [← (X.stalk x).toRing.mul_assoc]; exact hy⟩
      add_assoc := fun a b c => Subtype.ext ((X.sec W hW).add_assoc a.1 b.1 c.1)
      zero_add := fun a => Subtype.ext ((X.sec W hW).zero_add a.1)
      add_comm := fun a b => Subtype.ext ((X.sec W hW).add_comm a.1 b.1)
      add_left_neg := fun a => Subtype.ext ((X.sec W hW).add_left_neg a.1)
      one_smul := fun a => Subtype.ext ((X.sec W hW).one_mul a.1)
      mul_smul := fun r s a => Subtype.ext ((X.sec W hW).mul_assoc r s a.1)
      smul_add := fun r a b => Subtype.ext ((X.sec W hW).left_distrib r a.1 b.1)
      add_smul := fun r s a => Subtype.ext (r_right_distrib (X.sec W hW) r s a.1)
    }
    res := fun hW hV hVW t => ⟨(X.res hW hV hVW).toFun t.1, fun x hx hnotU => by
      rw [X.germ_res]; exact t.2 x (hVW x hx) hnotU⟩
    res_add := fun hW hV hVW m₁ m₂ => Subtype.ext ((X.res hW hV hVW).map_add m₁.1 m₂.1)
    res_smul := fun hW hV hVW r m => Subtype.ext ((X.res hW hV hVW).map_mul r m.1)
    res_id := fun hW m => Subtype.ext (X.res_id hW m.1)
    res_comp := fun hU' hV hW hVU hWV m => Subtype.ext (X.res_comp hU' hV hW hVU hWV m.1)
    sheaf_sep := fun hW I V hV hVW hcov m₁ m₂ hEq =>
      Subtype.ext (X.sheaf_sep hW I V hV hVW hcov m₁.1 m₂.1 (fun i => congrArg Subtype.val (hEq i)))
    sheaf_glue := fun hW I V hV hVW hcov m hcompat => by
      rcases X.sheaf_glue hW I V hV hVW hcov (fun i => (m i).1)
          (fun i j => congrArg Subtype.val (hcompat i j)) with ⟨t, ht⟩
      have htMem : Mem _ hW t := by
        intro x hx hnotU
        rcases hcov x hx with ⟨i, hxi⟩
        rw [← X.germ_res hW (hV i) (hVW i) x hxi t, ht i]
        exact (m i).2 x hxi hnotU
      exact ⟨⟨t, htMem⟩, fun i => Subtype.ext (ht i)⟩
  }
  {
    toMod := F
    isQCoh := fun V hV hVaff s hVs => by
      constructor
      · intro m hm
        have hzero : (X.res hV hVs (fun _ h => h.1)).toFun m.1 = (X.sec (principalOpen X V hV s) hVs).zero :=
          congrArg Subtype.val hm
        rcases affine_loc_inj X V hV hVaff s m.1 hVs hzero with ⟨k, hk⟩
        exact ⟨k, Subtype.ext hk⟩
      · intro t
        rcases affine_loc_surj X V hV hVaff s hVs t.1 with ⟨k, u, hu⟩
        have hsuMem : Mem V hV ((X.sec V hV).mul s u) := by
          intro x hx hnotU hunit
          rw [(X.germ hV x hx).map_mul] at hunit
          have hsUnit : IsUnit (X.stalk x).toRing ((X.germ hV x hx).toFun s) := by
            rcases hunit with ⟨y, hy⟩
            exact ⟨(X.stalk x).toRing.mul ((X.germ hV x hx).toFun u) y, by
              rw [← (X.stalk x).toRing.mul_assoc]; exact hy⟩
          have hxVs : principalOpen X V hV s x := ⟨hx, hsUnit⟩
          have huGerm : (X.germ hV x hx).toFun u =
              (X.stalk x).toRing.mul (rpow (X.stalk x).toRing ((X.germ hV x hx).toFun s) k)
                ((X.germ hVs x hxVs).toFun t.1) := by
            rw [← X.germ_res hV hVs (fun _ h => h.1) x hxVs u, hu,
                (X.germ hVs x hxVs).map_mul, hom_map_rpow, X.germ_res]
          rw [huGerm] at hunit
          apply t.2 x hxVs hnotU
          rcases hunit with ⟨y, hy⟩
          refine ⟨(X.stalk x).toRing.mul
            ((X.stalk x).toRing.mul ((X.germ hV x hx).toFun s)
              (rpow (X.stalk x).toRing ((X.germ hV x hx).toFun s) k)) y, ?_⟩
          rw [(X.stalk x).toRing.mul_comm ((X.germ hVs x hxVs).toFun t.1),
              (X.stalk x).toRing.mul_assoc,
              (X.stalk x).toRing.mul_comm y,
              ← (X.stalk x).toRing.mul_assoc,
              (X.stalk x).toRing.mul_assoc ((X.germ hV x hx).toFun s)]
          exact hy
        refine ⟨k + 1, ⟨(X.sec V hV).mul s u, hsuMem⟩, Subtype.ext ?_⟩
        show (X.res hV hVs (fun _ h => h.1)).toFun ((X.sec V hV).mul s u) =
             (X.sec (principalOpen X V hV s) hVs).mul
               (rpow (X.sec (principalOpen X V hV s) hVs) ((X.res hV hVs (fun _ h => h.1)).toFun s) (k + 1)) t.1
        rw [(X.res hV hVs (fun _ h => h.1)).map_mul, hu]
        show (X.sec _ hVs).mul ((X.res hV hVs _).toFun s)
               ((X.sec _ hVs).mul (rpow (X.sec _ hVs) ((X.res hV hVs _).toFun s) k) t.1) =
             (X.sec _ hVs).mul
               ((X.sec _ hVs).mul (rpow (X.sec _ hVs) ((X.res hV hVs _).toFun s) k) ((X.res hV hVs _).toFun s)) t.1
        rw [← (X.sec _ hVs).mul_assoc, (X.sec _ hVs).mul_comm ((X.res hV hVs _).toFun s)]
  }

/-- Key affine lemma for `genIdealSheaf`: if `V` is an affine open, `s ∈ O_X(V)`, and `t ∈ O_X(V_s)`
    locally lies in the ideal generated by `J ⊆ Γ(X, O_X)`, then `s^N * t` lifts to an element
    of `J * O_X(V)`. -/
private theorem affine_genIdeal_clear_denom (X : LocallyRingedSpace)
    (J : Ideal (X.sec (fun _ => True) X.isOpen_univ))
    (V : X.carrier → Prop) (hV : X.isOpen V) (hVaff : IsAffineOpen X V)
    (s : (X.sec V hV).carrier) (hVs : X.isOpen (principalOpen X V hV s))
    (t : (X.sec (principalOpen X V hV s) hVs).carrier)
    (hloc : ∀ x, principalOpen X V hV s x →
      ∃ W, ∃ hW : X.isOpen W, ∃ hWV : (∀ y, W y → principalOpen X V hV s y), W x ∧
        (genIdeal (X.sec W hW) (fun a => ∃ j, J.mem j ∧ a = (X.res X.isOpen_univ hW (fun _ _ => trivial)).toFun j)).mem
          ((X.res hVs hW hWV).toFun t)) :
    ∃ k : Nat, ∃ u : (X.sec V hV).carrier,
      (genIdeal (X.sec V hV) (fun a => ∃ j, J.mem j ∧ a = (X.res X.isOpen_univ hV (fun _ _ => trivial)).toFun j)).mem u ∧
      (X.res hV hVs (fun _ h => h.1)).toFun u =
      (X.sec (principalOpen X V hV s) hVs).mul
        (rpow (X.sec (principalOpen X V hV s) hVs) ((X.res hV hVs (fun _ h => h.1)).toFun s) k) t := by
  let IV : Ideal (X.sec V hV) :=
    genIdeal (X.sec V hV) (fun a => ∃ j, J.mem j ∧ a = (X.res X.isOpen_univ hV (fun _ _ => trivial)).toFun j)
  rcases affine_loc_surj X V hV hVaff s hVs t with ⟨m, u, hu⟩
  rcases hVaff with ⟨hV', R, φ, hφ⟩
  rcases affine_ring_correspondence X V hV R φ hφ with ⟨ψInv, hψInvInj, hψInvSurj, hψInvGerm⟩
  rcases hψInvSurj s with ⟨rs, hrs⟩
  -- Define the ideal S = { r ∈ R | ψInv(r) * u ∈ IV }
  let S : Ideal R := {
    mem := fun r => IV.mem ((X.sec V hV).mul (ψInv.toFun r) u)
    zero_mem := by rw [hom_map_zero, r_zero_mul]; exact IV.zero_mem
    add_mem := fun {r₁ r₂} h₁ h₂ => by
      rw [ψInv.map_add, r_right_distrib]; exact IV.add_mem h₁ h₂
    mul_mem := fun c {r} hr => by
      rw [ψInv.map_mul, (X.sec V hV).mul_assoc]; exact IV.mul_mem (ψInv.toFun c) hr
  }
  have hnoPrime : ∀ p : PrimeIdeal R, (∀ a, S.mem a → p.toIdeal.mem a) → p.toIdeal.mem rs := by
    intro p hpS
    by_contra hrsNot
    rcases hφ.2.1 p with ⟨⟨x, hx⟩, hφx⟩
    have hsxUnit : IsUnit (X.stalk x).toRing ((X.germ hV x hx).toFun s) := by
      rw [← hrs, hψInvGerm x hx rs]
      apply hom_map_isUnit (φ.stalkMap ⟨x, hx⟩)
      have hprs : ¬ (φ.toFun ⟨x, hx⟩).toIdeal.mem rs := by rw [hφx]; exact hrsNot
      refine ⟨locPrimeMk R (φ.toFun ⟨x, hx⟩) R.one rs hprs,
              @Quotient.sound _ (locPrimeSetoid R (φ.toFun ⟨x, hx⟩)) _ _ ⟨R.one, (φ.toFun ⟨x, hx⟩).one_not_mem, ?_⟩⟩
      show R.mul R.one (R.mul R.one (R.mul rs R.one)) = R.mul R.one (R.mul (R.mul R.one rs) R.one)
      rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul, r_mul_one]
    have hxVs : principalOpen X V hV s x := ⟨hx, hsxUnit⟩
    rcases hloc x hxVs with ⟨W, hW, hWVs, hxW, ⟨L, hL, htW⟩⟩
    -- W is open in V, so φ(W) is open in Spec R containing p = φ(x); pick basic open D(b) ⊆ φ(W)
    let WU : { y : X.carrier // V y } → Prop := fun y => W y.1
    have hWU : (openSubspace X V hV).isOpen WU := by
      have hEq : (fun y : X.carrier => ∃ _ : V y, W y) = W := by
        funext y; exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨(hWVs y h).1, h⟩⟩
      show X.isOpen (fun y => ∃ _ : V y, W y)
      rw [hEq]; exact hW
    rcases hφ.2.2.1 WU hWU (φ.toFun ⟨x, hx⟩) ⟨⟨x, hx⟩, hxW, rfl⟩ with ⟨b, hb, hsub⟩
    let rb := R.mul rs b
    have hrbNot : ¬ p.toIdeal.mem rb := by
      rw [← hφx]
      exact prime_mul_not_mem R (φ.toFun ⟨x, hx⟩) (by rw [hφx]; exact hrsNot) hb
    let f := ψInv.toFun rb
    have hVf : X.isOpen (principalOpen X V hV f) := principalOpen_isOpen_pf X V hV f
    have hVfW : ∀ y, principalOpen X V hV f y → W y := by
      intro y ⟨hyV, hyu⟩
      have hrbNotY : ¬ (φ.toFun ⟨y, hyV⟩).toIdeal.mem rb := by
        intro hmem
        dsimp only [f] at hyu
        rw [hψInvGerm y hyV rb] at hyu
        rcases φ.stalkMap_local ⟨y, hyV⟩ _ hyu with ⟨z, hz⟩
        refine Quotient.inductionOn z (fun pair hmul => ?_) hz
        rcases @Quotient.exact _ (locPrimeSetoid R (φ.toFun ⟨y, hyV⟩)) _ _ hmul with ⟨v, hv, heq⟩
        dsimp only at heq
        rw [R.one_mul, r_mul_one] at heq
        have h1 : (φ.toFun ⟨y, hyV⟩).toIdeal.mem (R.mul v (R.mul R.one pair.2.1)) := by
          rw [← heq]
          apply (φ.toFun ⟨y, hyV⟩).toIdeal.mul_mem v
          rw [R.mul_comm]
          exact (φ.toFun ⟨y, hyV⟩).toIdeal.mul_mem pair.1 hmem
        rw [R.one_mul] at h1
        exact prime_mul_not_mem R (φ.toFun ⟨y, hyV⟩) hv pair.2.2 h1
      have hbNotY : ¬ (φ.toFun ⟨y, hyV⟩).toIdeal.mem b :=
        fun h => hrbNotY ((φ.toFun ⟨y, hyV⟩).toIdeal.mul_mem rs h)
      rcases hsub (φ.toFun ⟨y, hyV⟩) hbNotY with ⟨⟨z, hzV⟩, hzW, hzEq⟩
      have hzy : z = y := congrArg Subtype.val (hφ.1 ⟨z, hzV⟩ ⟨y, hyV⟩ hzEq)
      exact hzy ▸ hzW
    -- Lift each coefficient c_k|_{V_f} of L to V after multiplying by f^K
    have hlift : ∀ q ∈ L, ∃ k : Nat, ∃ v : (X.sec V hV).carrier,
        (X.res hV hVf (fun _ h => h.1)).toFun v =
        (X.sec _ hVf).mul
          (rpow (X.sec _ hVf) ((X.res hV hVf (fun _ h => h.1)).toFun f) k)
          ((X.res hW hVf hVfW).toFun q.1) := by
      intro q _
      exact affine_loc_surj X V hV ⟨hV', R, φ, hφ⟩ f hVf ((X.res hW hVf hVfW).toFun q.1)
    have ⟨K, hK⟩ := list_max_nat _ L hlift
    -- Build lifted list L' in O_X(V) × O_X(V) whose sum equals f^K * t on V_f
    have hliftList : ∀ (M : List ((X.sec W hW).carrier × (X.sec W hW).carrier)),
        (∀ q ∈ M, q ∈ L) →
        ∃ M' : List ((X.sec V hV).carrier × (X.sec V hV).carrier),
          (∀ q ∈ M', ∃ j, J.mem j ∧ q.2 = (X.res X.isOpen_univ hV (fun _ _ => trivial)).toFun j) ∧
          ((M'.map (fun q => (X.sec V hV).mul q.1 q.2)).map (X.res hV hVf (fun _ h => h.1)).toFun) =
          ((M.map (fun q => (X.sec W hW).mul q.1 q.2)).map (X.res hW hVf hVfW).toFun).map
            ((X.sec _ hVf).mul (rpow (X.sec _ hVf) ((X.res hV hVf (fun _ h => h.1)).toFun f) K)) := by
      intro M
      induction M with
      | nil => intro _; exact ⟨[], ⟨fun _ h => (by cases h), rfl⟩⟩
      | cons a tl ih =>
        intro hML
        have haL : a ∈ L := hML a (List.Mem.head _)
        rcases ih (fun q hq => hML q (List.Mem.tail _ hq)) with ⟨tl', htl'Mem, htl'Eq⟩
        rcases hK a haL with ⟨k, hle, v, hvEq⟩
        rcases hL a haL with ⟨j, hjJ, hjEq⟩
        refine ⟨((X.sec V hV).mul (rpow (X.sec V hV) f (K - k)) v,
                 (X.res X.isOpen_univ hV (fun _ _ => trivial)).toFun j) :: tl', ?_, ?_⟩
        · intro q hq
          cases hq with
          | head => exact ⟨j, hjJ, rfl⟩
          | tail _ hq' => exact htl'Mem q hq'
        · show (X.res hV hVf _).toFun ((X.sec V hV).mul
                 ((X.sec V hV).mul (rpow (X.sec V hV) f (K - k)) v)
                 ((X.res X.isOpen_univ hV _).toFun j)) :: _ =
               (X.sec _ hVf).mul (rpow (X.sec _ hVf) ((X.res hV hVf _).toFun f) K)
                 ((X.res hW hVf hVfW).toFun ((X.sec W hW).mul a.1 a.2)) :: _
          refine congrArg₂ List.cons ?_ htl'Eq
          have hjRes : (X.res hW hVf hVfW).toFun a.2 =
              (X.res X.isOpen_univ hVf (fun _ _ => trivial)).toFun j := by
            rw [hjEq, X.res_comp]
          rw [(X.res hV hVf _).map_mul, (X.res hV hVf _).map_mul, hom_map_rpow, hvEq,
              X.res_comp, (X.res hW hVf hVfW).map_mul, hjRes,
              ← (X.sec _ hVf).mul_assoc, ← (X.sec _ hVf).mul_assoc, ← rpow_add, Nat.sub_add_cancel hle]
    rcases hliftList L (fun _ h => h) with ⟨L', hL'Cond, hL'Eq⟩
    have hL'Mem : IV.mem (listSum (X.sec V hV) (L'.map (fun q => (X.sec V hV).mul q.1 q.2))) :=
      ⟨L', hL'Cond, rfl⟩
    let w := listSum (X.sec V hV) (L'.map (fun q => (X.sec V hV).mul q.1 q.2))
    have hwEq : (X.res hV hVf (fun _ h => h.1)).toFun w =
        (X.sec _ hVf).mul (rpow (X.sec _ hVf) ((X.res hV hVf (fun _ h => h.1)).toFun f) K)
          ((X.res hVs hVf (fun y hy => hWVs y (hVfW y hy))).toFun t) := by
      dsimp only [w]
      rw [hom_map_listSum]
      have hresT : (X.res hVs hVf (fun y hy => hWVs y (hVfW y hy))).toFun t =
          (X.res hW hVf hVfW).toFun ((X.res hVs hW hWVs).toFun t) := (X.res_comp hVs hW hVf hWVs hVfW t).symm
      rw [hresT, htW, hom_map_listSum, listSum_mul_left, hL'Eq]
    -- Now on V_f, (f^K * u - s^m * w) vanishes!
    let diff := (X.sec V hV).add
      ((X.sec V hV).mul (rpow (X.sec V hV) f K) u)
      ((X.sec V hV).neg ((X.sec V hV).mul (rpow (X.sec V hV) s m) w))
    have hdiff0 : (X.res hV hVf (fun _ h => h.1)).toFun diff = (X.sec _ hVf).zero := by
      apply lrs_sec_eq_of_germs X hVf
      intro y hy
      have hyVs : principalOpen X V hV s y := hWVs y (hVfW y hy)
      rw [X.germ_res, hom_map_zero]
      dsimp only [diff]
      rw [(X.germ hV y hy.1).map_add, hom_map_neg, (X.germ hV y hy.1).map_mul, hom_map_rpow,
          (X.germ hV y hy.1).map_mul, hom_map_rpow]
      have huG : (X.germ hV y hy.1).toFun u =
          (X.stalk y).toRing.mul (rpow (X.stalk y).toRing ((X.germ hV y hy.1).toFun s) m)
            ((X.germ hVs y hyVs).toFun t) := by
        rw [← X.germ_res hV hVs (fun _ h => h.1) y hyVs u, hu,
            (X.germ hVs y hyVs).map_mul, hom_map_rpow, X.germ_res]
      have hwG : (X.germ hV y hy.1).toFun w =
          (X.stalk y).toRing.mul (rpow (X.stalk y).toRing ((X.germ hV y hy.1).toFun f) K)
            ((X.germ hVs y hyVs).toFun t) := by
        rw [← X.germ_res hV hVf (fun _ h => h.1) y hy w, hwEq,
            (X.germ hVf y hy).map_mul, hom_map_rpow, X.germ_res, X.germ_res]
      rw [huG, hwG, ← (X.stalk y).toRing.mul_assoc, ← (X.stalk y).toRing.mul_assoc,
          (X.stalk y).toRing.mul_comm (rpow _ ((X.germ hV y hy.1).toFun f) K),
          (X.stalk y).toRing.add_comm, (X.stalk y).toRing.add_left_neg]
    rcases affine_loc_inj X V hV ⟨hV', R, φ, hφ⟩ f diff hVf hdiff0 with ⟨n, hn⟩
    dsimp only [diff] at hn
    rw [(X.sec V hV).left_distrib, r_mul_neg] at hn
    have hEqV := r_eq_of_add_neg_eq_zero (X.sec V hV) hn
    rw [← (X.sec V hV).mul_assoc, ← rpow_add] at hEqV
    have hSmem : S.mem (rpow R rb (n + K)) := by
      show IV.mem ((X.sec V hV).mul (ψInv.toFun (rpow R rb (n + K))) u)
      rw [hom_map_rpow, hEqV]
      exact IV.mul_mem (rpow (X.sec V hV) f n) (IV.mul_mem (rpow (X.sec V hV) s m) hL'Mem)
    exact rpow_not_mem R p hrbNot (n + K) (hpS _ hSmem)
  rcases krull_lemma R S rs hnoPrime with ⟨n, hn⟩
  refine ⟨n + m, (X.sec V hV).mul (rpow (X.sec V hV) s n) u, ?_, ?_⟩
  · have h1 : IV.mem ((X.sec V hV).mul (ψInv.toFun (rpow R rs n)) u) := hn
    rw [hom_map_rpow, hrs] at h1
    exact h1
  · rw [(X.res hV hVs _).map_mul, hom_map_rpow, hu, ← (X.sec _ hVs).mul_assoc, ← rpow_add]

/-- The quasi-coherent ideal sheaf `K_J` locally generated by an ideal `J ⊆ Γ(X, O_X)`. -/
private def genIdealSheaf (X : LocallyRingedSpace)
    (J : Ideal (X.sec (fun _ => True) X.isOpen_univ)) : QCoh X :=
  let LocGen (W : X.carrier → Prop) (hW : X.isOpen W) (t : (X.sec W hW).carrier) : Prop :=
    ∀ x (hx : W x), ∃ V, ∃ hV : X.isOpen V, ∃ hVW : (∀ y, V y → W y), V x ∧
      (genIdeal (X.sec V hV) (fun a => ∃ j, J.mem j ∧ a = (X.res X.isOpen_univ hV (fun _ _ => trivial)).toFun j)).mem
        ((X.res hW hV hVW).toFun t)
  let F : OModule X := {
    sec := fun W hW => {
      carrier := { t : (X.sec W hW).carrier // LocGen W hW t }
      zero := ⟨(X.sec W hW).zero, fun x hx => ⟨W, hW, fun _ h => h, hx, by
        rw [hom_map_zero]; exact (genIdeal _ _).zero_mem⟩⟩
      add := fun t₁ t₂ => ⟨(X.sec W hW).add t₁.1 t₂.1, fun x hx => by
        rcases t₁.2 x hx with ⟨V₁, hV₁, hV₁W, hx₁, ht₁⟩
        rcases t₂.2 x hx with ⟨V₂, hV₂, hV₂W, hx₂, ht₂⟩
        let V := fun y => V₁ y ∧ V₂ y
        have hV : X.isOpen V := X.isOpen_inter V₁ V₂ hV₁ hV₂
        refine ⟨V, hV, fun y hy => hV₁W y hy.1, ⟨hx₁, hx₂⟩, ?_⟩
        rw [(X.res hW hV _).map_add]
        have h1 : (X.res hW hV (fun y hy => hV₁W y hy.1)).toFun t₁.1 =
            (X.res hV₁ hV (fun _ h => h.1)).toFun ((X.res hW hV₁ hV₁W).toFun t₁.1) := (X.res_comp _ _ _ _ _ _).symm
        have h2 : (X.res hW hV (fun y hy => hV₁W y hy.1)).toFun t₂.1 =
            (X.res hV₂ hV (fun _ h => h.2)).toFun ((X.res hW hV₂ hV₂W).toFun t₂.1) := (X.res_comp hW hV₂ hV hV₂W (fun _ h => h.2) t₂.1).symm
        rw [h1, h2]
        apply (genIdeal _ _).add_mem
        · exact genIdeal_map (X.res hV₁ hV (fun _ h => h.1)) _ _ (fun _ ⟨j, hj, ha⟩ => ⟨j, hj, by rw [ha, X.res_comp]⟩) ht₁
        · exact genIdeal_map (X.res hV₂ hV (fun _ h => h.2)) _ _ (fun _ ⟨j, hj, ha⟩ => ⟨j, hj, by rw [ha, X.res_comp]⟩) ht₂⟩
      neg := fun t => ⟨(X.sec W hW).neg t.1, fun x hx => by
        rcases t.2 x hx with ⟨V, hV, hVW, hxV, ht⟩
        exact ⟨V, hV, hVW, hxV, by rw [hom_map_neg]; exact ideal_neg_mem _ _ ht⟩⟩
      smul := fun r t => ⟨(X.sec W hW).mul r t.1, fun x hx => by
        rcases t.2 x hx with ⟨V, hV, hVW, hxV, ht⟩
        exact ⟨V, hV, hVW, hxV, by rw [(X.res hW hV hVW).map_mul]; exact (genIdeal _ _).mul_mem _ ht⟩⟩
      add_assoc := fun a b c => Subtype.ext ((X.sec W hW).add_assoc a.1 b.1 c.1)
      zero_add := fun a => Subtype.ext ((X.sec W hW).zero_add a.1)
      add_comm := fun a b => Subtype.ext ((X.sec W hW).add_comm a.1 b.1)
      add_left_neg := fun a => Subtype.ext ((X.sec W hW).add_left_neg a.1)
      one_smul := fun a => Subtype.ext ((X.sec W hW).one_mul a.1)
      mul_smul := fun r s a => Subtype.ext ((X.sec W hW).mul_assoc r s a.1)
      smul_add := fun r a b => Subtype.ext ((X.sec W hW).left_distrib r a.1 b.1)
      add_smul := fun r s a => Subtype.ext (r_right_distrib (X.sec W hW) r s a.1)
    }
    res := fun {W V} hW hV hVW t => ⟨(X.res hW hV hVW).toFun t.1, fun x hx => by
      rcases t.2 x (hVW x hx) with ⟨V', hV', hV'W, hxV', ht⟩
      refine ⟨fun y => V' y ∧ V y, X.isOpen_inter V' V hV' hV, fun _ h => h.2, ⟨hxV', hx⟩, ?_⟩
      rw [X.res_comp]
      have hEq : (X.res hW (X.isOpen_inter V' V hV' hV) (fun y h => hVW y h.2)).toFun t.1 =
          (X.res hV' (X.isOpen_inter V' V hV' hV) (fun _ h => h.1)).toFun ((X.res hW hV' hV'W).toFun t.1) :=
        (X.res_comp hW hV' (X.isOpen_inter V' V hV' hV) hV'W (fun _ h => h.1) t.1).symm
      rw [hEq]
      exact genIdeal_map (X.res hV' (X.isOpen_inter V' V hV' hV) (fun _ h => h.1)) _ _
        (fun _ ⟨j, hj, ha⟩ => ⟨j, hj, by rw [ha, X.res_comp]⟩) ht⟩
    res_add := fun hW hV hVW m₁ m₂ => Subtype.ext ((X.res hW hV hVW).map_add m₁.1 m₂.1)
    res_smul := fun hW hV hVW r m => Subtype.ext ((X.res hW hV hVW).map_mul r m.1)
    res_id := fun hW m => Subtype.ext (X.res_id hW m.1)
    res_comp := fun hU' hV hW hVU hWV m => Subtype.ext (X.res_comp hU' hV hW hVU hWV m.1)
    sheaf_sep := fun hW I V hV hVW hcov m₁ m₂ hEq =>
      Subtype.ext (X.sheaf_sep hW I V hV hVW hcov m₁.1 m₂.1 (fun i => congrArg Subtype.val (hEq i)))
    sheaf_glue := fun hW I V hV hVW hcov m hcompat => by
      rcases X.sheaf_glue hW I V hV hVW hcov (fun i => (m i).1)
          (fun i j => congrArg Subtype.val (hcompat i j)) with ⟨t, ht⟩
      have htMem : LocGen _ hW t := by
        intro x hx
        rcases hcov x hx with ⟨i, hxi⟩
        rcases (m i).2 x hxi with ⟨V', hV', hV'Vi, hxV', hm'⟩
        refine ⟨V', hV', fun y hy => hVW i y (hV'Vi y hy), hxV', ?_⟩
        rw [← X.res_comp hW (hV i) hV' (hVW i) hV'Vi t, ht i]
        exact hm'
      exact ⟨⟨t, htMem⟩, fun i => Subtype.ext (ht i)⟩
  }
  {
    toMod := F
    isQCoh := fun V hV hVaff s hVs => by
      constructor
      · intro m hm
        have hzero : (X.res hV hVs (fun _ h => h.1)).toFun m.1 = (X.sec (principalOpen X V hV s) hVs).zero :=
          congrArg Subtype.val hm
        rcases affine_loc_inj X V hV hVaff s m.1 hVs hzero with ⟨k, hk⟩
        exact ⟨k, Subtype.ext hk⟩
      · intro t
        rcases affine_genIdeal_clear_denom X J V hV hVaff s hVs t.1 t.2 with ⟨k, u, huMem, huEq⟩
        have huLoc : LocGen V hV u := fun x hx => ⟨V, hV, fun _ h => h, hx, by rw [X.res_id]; exact huMem⟩
        exact ⟨k, ⟨u, huLoc⟩, Subtype.ext huEq⟩
  }

/-- Under `Tag01BHAdjunctionEquiv X`, a morphism of quasi-coherent sheaves that is bijective
    on global sections is bijective on every open set. -/
private theorem adj_reflects_iso (X : Scheme) (E : Tag01BHAdjunctionEquiv X)
    {F G : QCoh X.toLRS} (φ : OModuleHom F.toMod G.toMod)
    (hinj : ∀ x y, (globalSecMap X.toLRS φ).toFun x = (globalSecMap X.toLRS φ).toFun y → x = y)
    (hsurj : ∀ y, ∃ x, (globalSecMap X.toLRS φ).toFun x = y) :
    ∀ U (hU : X.toLRS.isOpen U),
      (∀ x y, φ.secMap U hU x = φ.secMap U hU y → x = y) ∧
      (∀ y, ∃ x, φ.secMap U hU x = y) := by
  let gFun : (globalSecMod X.toLRS G.toMod).carrier → (globalSecMod X.toLRS F.toMod).carrier :=
    fun y => Classical.choose (hsurj y)
  have hgRight : ∀ y, (globalSecMap X.toLRS φ).toFun (gFun y) = y :=
    fun y => Classical.choose_spec (hsurj y)
  have hgLeft : ∀ x, gFun ((globalSecMap X.toLRS φ).toFun x) = x :=
    fun x => hinj _ _ (hgRight _)
  let g : RModHom (globalSecMod X.toLRS G.toMod) (globalSecMod X.toLRS F.toMod) := {
    toFun := gFun
    map_add := fun a b => hinj _ _ (by rw [hgRight, (globalSecMap X.toLRS φ).map_add, hgRight, hgRight])
    map_smul := fun r a => hinj _ _ (by rw [hgRight, (globalSecMap X.toLRS φ).map_smul, hgRight])
  }
  have hrmodExt : ∀ {R : CommRing} {M N : RMod R} {f₁ f₂ : RModHom M N},
      (∀ y, f₁.toFun y = f₂.toFun y) → f₁ = f₂ := by
    intro R M N f₁ f₂ h
    cases f₁; cases f₂; congr 1; exact funext h
  have hcomp1 : ({ toFun := fun y => g.toFun ((globalSecMap X.toLRS φ).toFun y),
                   map_add := fun a b => by rw [(globalSecMap X.toLRS φ).map_add, g.map_add],
                   map_smul := fun r a => by rw [(globalSecMap X.toLRS φ).map_smul, g.map_smul]
                   : RModHom (globalSecMod X.toLRS F.toMod) (globalSecMod X.toLRS F.toMod) }) =
                { toFun := fun y => y, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl } :=
    hrmodExt hgLeft
  have hcomp2 : ({ toFun := fun y => (globalSecMap X.toLRS φ).toFun (g.toFun y),
                   map_add := fun a b => by rw [g.map_add, (globalSecMap X.toLRS φ).map_add],
                   map_smul := fun r a => by rw [g.map_smul, (globalSecMap X.toLRS φ).map_smul]
                   : RModHom (globalSecMod X.toLRS G.toMod) (globalSecMod X.toLRS G.toMod) }) =
                { toFun := fun y => y, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl } :=
    hrmodExt hgRight
  intro U hU
  have htildeInvL : ∀ z, (E.tildeMap g).secMap U hU ((E.tildeMap (globalSecMap X.toLRS φ)).secMap U hU z) = z := by
    intro z
    rw [← E.tilde_comp (globalSecMap X.toLRS φ) g U hU z, hcomp1]
    exact E.tilde_id _ U hU z
  have htildeInvR : ∀ z, (E.tildeMap (globalSecMap X.toLRS φ)).secMap U hU ((E.tildeMap g).secMap U hU z) = z := by
    intro z
    rw [← E.tilde_comp g (globalSecMap X.toLRS φ) U hU z, hcomp2]
    exact E.tilde_id _ U hU z
  constructor
  · intro x₁ x₂ hEq
    rcases (E.counit_bij F U hU).2 x₁ with ⟨z₁, hz₁⟩
    rcases (E.counit_bij F U hU).2 x₂ with ⟨z₂, hz₂⟩
    rw [← hz₁, ← hz₂, E.counit_nat φ U hU z₁, E.counit_nat φ U hU z₂] at hEq
    have h1 := (E.counit_bij G U hU).1 _ _ hEq
    have h2 : z₁ = z₂ := by rw [← htildeInvL z₁, ← htildeInvL z₂, h1]
    rw [← hz₁, ← hz₂, h2]
  · intro y
    rcases (E.counit_bij G U hU).2 y with ⟨w, hw⟩
    refine ⟨(E.counit F).secMap U hU ((E.tildeMap g).secMap U hU w), ?_⟩
    rw [E.counit_nat φ U hU, htildeInvR w, hw]

/-- If `s ∈ Γ(X, O_X)` annihilates a `Γ(X, O_X)`-module `M`, then `s|_U` annihilates `(E.tilde M)(U)`
    for every open set `U ⊆ X`. -/
private theorem adj_tilde_annihilate (X : Scheme) (E : Tag01BHAdjunctionEquiv X)
    (M : RMod (globalSec X.toLRS)) (s : (X.toLRS.sec (fun _ => True) X.toLRS.isOpen_univ).carrier)
    (hann : ∀ m : M.carrier, M.smul s m = M.zero)
    (U : X.toLRS.carrier → Prop) (hU : X.toLRS.isOpen U)
    (x : ((E.tilde M).toMod.sec U hU).carrier) :
    ((E.tilde M).toMod.sec U hU).smul
      ((X.toLRS.res X.toLRS.isOpen_univ hU (fun _ _ => trivial)).toFun s) x =
    ((E.tilde M).toMod.sec U hU).zero := by
  let F := (E.tilde M).toMod
  let σ : OModuleHom F F := {
    secMap := fun V hV y => (F.sec V hV).smul ((X.toLRS.res X.toLRS.isOpen_univ hV (fun _ _ => trivial)).toFun s) y
    map_add := fun V hV y₁ y₂ => (F.sec V hV).smul_add _ y₁ y₂
    map_smul := fun V hV r y => by
      rw [← (F.sec V hV).mul_smul, ← (F.sec V hV).mul_smul, (X.toLRS.sec V hV).mul_comm]
    map_res := fun hV hW hWV y => by
      rw [F.res_smul, X.toLRS.res_comp]
  }
  let zeroHom : OModuleHom F F := {
    secMap := fun V hV _ => (F.sec V hV).zero
    map_add := fun V hV _ _ => ((F.sec V hV).zero_add _).symm
    map_smul := fun V hV r _ => (rmod_smul_zero (F.sec V hV) r).symm
    map_res := fun hV hW hWV _ => by
      have h := F.res_smul hV hW hWV (X.toLRS.sec _ hV).zero (F.sec _ hV).zero
      rw [rmod_smul_zero, hom_map_zero, rmod_zero_smul] at h
      exact h
  }
  have hGlobEq : globalSecMap X.toLRS σ = globalSecMap X.toLRS zeroHom := by
    have hfun : (globalSecMap X.toLRS σ).toFun = (globalSecMap X.toLRS zeroHom).toFun := by
      funext y
      rcases (E.unit_bij M).2 y with ⟨m, rfl⟩
      change (globalSecMod X.toLRS (E.tilde M).toMod).smul
             ((X.toLRS.res X.toLRS.isOpen_univ X.toLRS.isOpen_univ (fun _ _ => trivial)).toFun s)
             ((E.unit M).toFun m) = (globalSecMod X.toLRS (E.tilde M).toMod).zero
      have hres : (X.toLRS.res X.toLRS.isOpen_univ X.toLRS.isOpen_univ (fun _ _ => trivial)).toFun s = s :=
        X.toLRS.res_id X.toLRS.isOpen_univ s
      rw [hres]
      exact ((E.unit M).map_smul s m).symm.trans (by rw [hann m, rmod_hom_map_zero])
    cases hσ : globalSecMap X.toLRS σ with
    | mk f1 a1 s1 =>
      cases hz : globalSecMap X.toLRS zeroHom with
      | mk f2 a2 s2 =>
        rw [hσ, hz] at hfun
        dsimp only at hfun
        subst hfun
        rfl
  rcases (E.counit_bij (E.tilde M) U hU).2 x with ⟨z, rfl⟩
  have h1 := E.counit_nat σ U hU z
  have h2 := E.counit_nat zeroHom U hU z
  rw [hGlobEq] at h1
  exact h1.trans h2.symm

/-- Quotient `R`-module `R / I`. -/
private def quotModSetoid (R : CommRing) (I : Ideal R) : Setoid R.carrier where
  r a b := I.mem (R.add a (R.neg b))
  iseqv := {
    refl := fun a => by rw [r_add_right_neg]; exact I.zero_mem
    symm := fun {a b} h => by
      have h1 := ideal_neg_mem R I h

      have hnegAdd : ∀ x y : R.carrier, R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
        intro x y
        have hsum : R.add (R.add (R.neg x) (R.neg y)) (R.add x y) = R.zero := by
          rw [R.add_assoc, ← R.add_assoc (R.neg y), R.add_comm (R.neg y) x, R.add_assoc x,
              R.add_left_neg, r_add_zero, R.add_left_neg]
        have h3 := congrArg (fun z => R.add (R.neg (R.add x y)) z) hsum
        rw [R.add_comm (R.neg (R.add x y)) (R.add _ _), R.add_assoc, R.add_comm (R.add x y),
            R.add_left_neg, r_add_zero, r_add_zero] at h3
        exact h3.symm
      rw [hnegAdd, r_neg_neg, R.add_comm] at h1
      exact h1
    trans := fun {a b c} h₁ h₂ => by
      have h := I.add_mem h₁ h₂
      have hEq : R.add (R.add a (R.neg b)) (R.add b (R.neg c)) = R.add a (R.neg c) := by
        rw [R.add_assoc, ← R.add_assoc (R.neg b), R.add_left_neg, R.zero_add]
      rw [hEq] at h
      exact h
  }

private def quotMod (R : CommRing) (I : Ideal R) : RMod R where
  carrier := Quotient (quotModSetoid R I)
  zero := @Quotient.mk _ (quotModSetoid R I) R.zero
  add := Quotient.lift₂
    (fun a b => @Quotient.mk _ (quotModSetoid R I) (R.add a b))
    (fun a₁ b₁ a₂ b₂ ha hb => @Quotient.sound _ (quotModSetoid R I) _ _ (by
      show I.mem (R.add (R.add a₁ b₁) (R.neg (R.add a₂ b₂)))
      have h := I.add_mem ha hb
      have hnegAdd : R.neg (R.add a₂ b₂) = R.add (R.neg a₂) (R.neg b₂) := by
        have hsum : R.add (R.add (R.neg a₂) (R.neg b₂)) (R.add a₂ b₂) = R.zero := by
          rw [R.add_assoc, ← R.add_assoc (R.neg b₂), R.add_comm (R.neg b₂) a₂, R.add_assoc a₂,
              R.add_left_neg, r_add_zero, R.add_left_neg]
        have h3 := congrArg (fun z => R.add (R.neg (R.add a₂ b₂)) z) hsum
        rw [R.add_comm (R.neg (R.add a₂ b₂)) (R.add _ _), R.add_assoc, R.add_comm (R.add a₂ b₂),
            R.add_left_neg, r_add_zero, r_add_zero] at h3
        exact h3.symm
      rw [hnegAdd]
      have hre : R.add (R.add a₁ b₁) (R.add (R.neg a₂) (R.neg b₂)) =
          R.add (R.add a₁ (R.neg a₂)) (R.add b₁ (R.neg b₂)) := by
        rw [R.add_assoc, ← R.add_assoc b₁, R.add_comm b₁ (R.neg a₂), R.add_assoc (R.neg a₂), ← R.add_assoc]
      rw [hre]; exact h))
  neg := Quotient.lift
    (fun a => @Quotient.mk _ (quotModSetoid R I) (R.neg a))
    (fun a₁ a₂ ha => @Quotient.sound _ (quotModSetoid R I) _ _ (by
      show I.mem (R.add (R.neg a₁) (R.neg (R.neg a₂)))
      have h := ideal_neg_mem R I ha
      have hnegAdd : R.neg (R.add a₁ (R.neg a₂)) = R.add (R.neg a₁) (R.neg (R.neg a₂)) := by
        have hsum : R.add (R.add (R.neg a₁) (R.neg (R.neg a₂))) (R.add a₁ (R.neg a₂)) = R.zero := by
          rw [R.add_assoc, ← R.add_assoc (R.neg (R.neg a₂)), R.add_comm (R.neg (R.neg a₂)) a₁,
              R.add_assoc a₁, R.add_left_neg, r_add_zero, R.add_left_neg]
        have h3 := congrArg (fun z => R.add (R.neg (R.add a₁ (R.neg a₂))) z) hsum
        rw [R.add_comm (R.neg (R.add a₁ (R.neg a₂))) (R.add _ _), R.add_assoc,
            R.add_comm (R.add a₁ (R.neg a₂)), R.add_left_neg, r_add_zero, r_add_zero] at h3
        exact h3.symm
      rw [← hnegAdd]; exact h))
  smul := fun r => Quotient.lift
    (fun a => @Quotient.mk _ (quotModSetoid R I) (R.mul r a))
    (fun a₁ a₂ ha => @Quotient.sound _ (quotModSetoid R I) _ _ (by
      show I.mem (R.add (R.mul r a₁) (R.neg (R.mul r a₂)))
      have h := I.mul_mem r ha
      rw [R.left_distrib, r_mul_neg] at h
      exact h))
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
    congrArg (@Quotient.mk _ (quotModSetoid R I)) (R.add_assoc x y z)
  zero_add := fun a => Quotient.inductionOn a fun x =>
    congrArg (@Quotient.mk _ (quotModSetoid R I)) (R.zero_add x)
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y =>
    congrArg (@Quotient.mk _ (quotModSetoid R I)) (R.add_comm x y)
  add_left_neg := fun a => Quotient.inductionOn a fun x =>
    congrArg (@Quotient.mk _ (quotModSetoid R I)) (R.add_left_neg x)
  one_smul := fun a => Quotient.inductionOn a fun x =>
    congrArg (@Quotient.mk _ (quotModSetoid R I)) (R.one_mul x)
  mul_smul := fun r s a => Quotient.inductionOn a fun x =>
    congrArg (@Quotient.mk _ (quotModSetoid R I)) (R.mul_assoc r s x)
  smul_add := fun r a b => Quotient.inductionOn₂ a b fun x y =>
    congrArg (@Quotient.mk _ (quotModSetoid R I)) (R.left_distrib r x y)
  add_smul := fun r s a => Quotient.inductionOn a fun x =>
    congrArg (@Quotient.mk _ (quotModSetoid R I)) (r_right_distrib R r s x)

/-- From `Tag01BHAdjunctionEquiv X`, construct a finite list `L` with `∑ c_i s_i = 1` in `Γ(X, O_X)`
    such that each `X_{s_i}` lies inside an affine open subset of `X`. -/
private theorem exists_affine_principal_cover (X : Scheme) (E : Tag01BHAdjunctionEquiv X) :
    ∃ L : List ((X.toLRS.sec (fun _ => True) X.toLRS.isOpen_univ).carrier ×
                (X.toLRS.sec (fun _ => True) X.toLRS.isOpen_univ).carrier),
      listSum (X.toLRS.sec (fun _ => True) X.toLRS.isOpen_univ)
        (L.map (fun p => (X.toLRS.sec (fun _ => True) X.toLRS.isOpen_univ).mul p.1 p.2)) =
        (X.toLRS.sec (fun _ => True) X.toLRS.isOpen_univ).one ∧
      ∀ p ∈ L, ∃ U, IsAffineOpen X.toLRS U ∧
        ∀ x, principalOpen X.toLRS (fun _ => True) X.toLRS.isOpen_univ p.2 x → U x := by
  let A := X.toLRS.sec (fun _ => True) X.toLRS.isOpen_univ
  -- Step 1: For every x ∈ X, there exists s ∈ A with x ∈ X_s ⊆ U for some affine open U.
  have hpoint : ∀ x : X.toLRS.carrier,
      ∃ s : A.carrier,
        principalOpen X.toLRS (fun _ => True) X.toLRS.isOpen_univ s x ∧
        ∃ U, IsAffineOpen X.toLRS U ∧
          ∀ y, principalOpen X.toLRS (fun _ => True) X.toLRS.isOpen_univ s y → U y := by
    intro x
    rcases X.affineCover x with ⟨U, hUaff, hxU⟩
    have hU : X.toLRS.isOpen U := hUaff.1
    let IU := reducedIdealSheaf X.toLRS U
    let JU : Ideal A := {
      mem := fun s => ∀ y, ¬ U y → ¬ IsUnit (X.toLRS.stalk y).toRing ((X.toLRS.germ X.toLRS.isOpen_univ y trivial).toFun s)
      zero_mem := fun y _ ⟨z, hz⟩ => by
        rw [hom_map_zero, r_zero_mul] at hz
        exact (X.toLRS.stalk y).nontrivial hz.symm
      add_mem := fun {a b} ha hb y hnotU hu => by
        rw [(X.toLRS.germ X.toLRS.isOpen_univ y trivial).map_add] at hu
        rcases (X.toLRS.stalk y).isLocal _ _ hu with h1 | h2
        · exact ha y hnotU h1
        · exact hb y hnotU h2
      mul_mem := fun r {a} ha y hnotU ⟨z, hz⟩ => by
        rw [(X.toLRS.germ X.toLRS.isOpen_univ y trivial).map_mul,
            (X.toLRS.stalk y).toRing.mul_comm ((X.toLRS.germ X.toLRS.isOpen_univ y trivial).toFun r)] at hz
        exact ha y hnotU ⟨(X.toLRS.stalk y).toRing.mul ((X.toLRS.germ X.toLRS.isOpen_univ y trivial).toFun r) z, by
          rw [← (X.toLRS.stalk y).toRing.mul_assoc]; exact hz⟩
    }
    let KU := genIdealSheaf X.toLRS JU
    -- Inclusion ι : KU ↪ IU
    let ι : OModuleHom KU.toMod IU.toMod := {
      secMap := fun W hW t => ⟨t.1, fun y hy hnotU => by
        rcases t.2 y hy with ⟨V, hV, hVW, hyV, ⟨L, hL, htV⟩⟩
        rw [← X.toLRS.germ_res hW hV hVW y hyV t.1, htV, hom_map_listSum]
        intro hunit
        rcases localRing_unit_of_listSum_unit (X.toLRS.stalk y) _ hunit with ⟨z, hzMem, hzUnit⟩
        rcases List.mem_map.mp hzMem with ⟨prod, hprodMem, rfl⟩
        rcases List.mem_map.mp hprodMem with ⟨q, hqL, rfl⟩
        rcases hL q hqL with ⟨j, hjJU, hq2⟩
        rw [(X.toLRS.germ hV y hyV).map_mul, hq2, X.toLRS.germ_res] at hzUnit
        apply hjJU y hnotU
        rcases hzUnit with ⟨inv, hinv⟩
        refine ⟨(X.toLRS.stalk y).toRing.mul ((X.toLRS.germ hV y hyV).toFun q.1) inv, ?_⟩
        rw [(X.toLRS.stalk y).toRing.mul_comm ((X.toLRS.germ X.toLRS.isOpen_univ y trivial).toFun j),
            (X.toLRS.stalk y).toRing.mul_assoc, (X.toLRS.stalk y).toRing.mul_comm inv,
            ← (X.toLRS.stalk y).toRing.mul_assoc]
        exact hinv⟩
      map_add := fun _ _ _ _ => rfl
      map_smul := fun _ _ _ _ => rfl
      map_res := fun _ _ _ _ => rfl
    }
    have hιInj : ∀ a b, (globalSecMap X.toLRS ι).toFun a = (globalSecMap X.toLRS ι).toFun b → a = b :=
      fun _ _ h => Subtype.ext (congrArg (fun z => z.1) h)
    have hιSurj : ∀ b, ∃ a, (globalSecMap X.toLRS ι).toFun a = b := by
      intro b
      have hbJU : JU.mem b.1 := fun y hnotU => b.2 y trivial hnotU
      have hbLoc : ∀ y (_ : True), ∃ V, ∃ hV : X.toLRS.isOpen V, ∃ hVW : (∀ z, V z → True), V y ∧
          (genIdeal (X.toLRS.sec V hV)
            (fun a => ∃ j, JU.mem j ∧ a = (X.toLRS.res X.toLRS.isOpen_univ hV (fun _ _ => trivial)).toFun j)).mem
            ((X.toLRS.res X.toLRS.isOpen_univ hV hVW).toFun b.1) := by
        intro y _
        refine ⟨fun _ => True, X.toLRS.isOpen_univ, fun _ _ => trivial, trivial, ?_⟩
        rw [X.toLRS.res_id]
        exact genIdeal_subset _ _ ⟨b.1, hbJU, (X.toLRS.res_id X.toLRS.isOpen_univ b.1).symm⟩
      exact ⟨⟨b.1, hbLoc⟩, Subtype.ext rfl⟩
    have hιU := adj_reflects_iso X E ι hιInj hιSurj U hU
    -- 1 ∈ IU(U) vacuously
    let oneIU : (IU.toMod.sec U hU).carrier := ⟨(X.toLRS.sec U hU).one, fun _ hx hnotU => False.elim (hnotU hx)⟩
    rcases hιU.2 oneIU with ⟨oneKU, honeKU⟩
    have honeVal : oneKU.1 = (X.toLRS.sec U hU).one := congrArg Subtype.val honeKU
    -- Use affine_genIdeal_clear_denom on U with s = 1 to express 1 ∈ genIdeal_U(JU)
    have hU1Eq : principalOpen X.toLRS U hU (X.toLRS.sec U hU).one = U := by
      funext y; exact propext ⟨fun h => h.1, fun hy => ⟨hy, (X.toLRS.stalk y).toRing.one, by
        rw [(X.toLRS.germ hU y hy).map_one, (X.toLRS.stalk y).toRing.one_mul]⟩⟩
    have hU1 : X.toLRS.isOpen (principalOpen X.toLRS U hU (X.toLRS.sec U hU).one) := hU1Eq.symm ▸ hU
    have hloc1 : ∀ y (hy : principalOpen X.toLRS U hU (X.toLRS.sec U hU).one y),
        ∃ W, ∃ hW : X.toLRS.isOpen W, ∃ hWV : (∀ z, W z → principalOpen X.toLRS U hU (X.toLRS.sec U hU).one z), W y ∧
          (genIdeal (X.toLRS.sec W hW)
            (fun a => ∃ j, JU.mem j ∧ a = (X.toLRS.res X.toLRS.isOpen_univ hW (fun _ _ => trivial)).toFun j)).mem
            ((X.toLRS.res hU1 hW hWV).toFun ((X.toLRS.res hU hU1 (fun _ h => h.1)).toFun oneKU.1)) := by
      intro y hy
      rcases oneKU.2 y hy.1 with ⟨W, hW, hWU, hyW, hmemW⟩
      refine ⟨W, hW, fun z hz => hU1Eq.symm ▸ hWU z hz, hyW, ?_⟩
      rw [X.toLRS.res_comp]
      exact hmemW
    rcases affine_genIdeal_clear_denom X.toLRS JU U hU hUaff (X.toLRS.sec U hU).one hU1
        ((X.toLRS.res hU hU1 (fun _ h => h.1)).toFun oneKU.1) hloc1 with ⟨k, u, ⟨L, hL, huEq⟩, huRes⟩
    have hu1 : u = (X.toLRS.sec U hU).one := by
      apply lrs_sec_eq_of_germs X.toLRS hU
      intro y hy
      have hy1 : principalOpen X.toLRS U hU (X.toLRS.sec U hU).one y := hU1Eq.symm ▸ hy
      rw [← X.toLRS.germ_res hU hU1 (fun _ h => h.1) y hy1 u, huRes,
          (X.toLRS.germ hU1 y hy1).map_mul, hom_map_rpow, (X.toLRS.res hU hU1 _).map_one,
          (X.toLRS.germ hU1 y hy1).map_one, rpow_one_base, (X.toLRS.stalk y).toRing.one_mul,
          X.toLRS.germ_res, honeVal]
    -- At x ∈ U, 1 = ∑ c_k (s_k|_U) has a unit summand, giving s_k ∈ JU with x ∈ X_{s_k} ⊆ U!
    have hsum1 : listSum (X.toLRS.stalk x).toRing
        ((L.map (fun q => (X.toLRS.sec U hU).mul q.1 q.2)).map (X.toLRS.germ hU x hxU).toFun) =
        (X.toLRS.stalk x).toRing.one := by
      rw [← hom_map_listSum, ← huEq, hu1, (X.toLRS.germ hU x hxU).map_one]
    have hunit1 : IsUnit (X.toLRS.stalk x).toRing
        (listSum (X.toLRS.stalk x).toRing
          ((L.map (fun q => (X.toLRS.sec U hU).mul q.1 q.2)).map (X.toLRS.germ hU x hxU).toFun)) :=
      ⟨(X.toLRS.stalk x).toRing.one, by rw [hsum1, (X.toLRS.stalk x).toRing.one_mul]⟩
    rcases localRing_unit_of_listSum_unit (X.toLRS.stalk x) _ hunit1 with ⟨z, hzMem, hzUnit⟩
    rcases List.mem_map.mp hzMem with ⟨prod, hprodMem, rfl⟩
    rcases List.mem_map.mp hprodMem with ⟨q, hqL, rfl⟩
    rcases hL q hqL with ⟨s, hsJU, hq2⟩
    refine ⟨s, ⟨trivial, ?_⟩, U, hUaff, fun y hy => ?_⟩
    · rw [(X.toLRS.germ hU x hxU).map_mul, hq2, X.toLRS.germ_res] at hzUnit
      rcases hzUnit with ⟨inv, hinv⟩
      refine ⟨(X.toLRS.stalk x).toRing.mul ((X.toLRS.germ hU x hxU).toFun q.1) inv, ?_⟩
      rw [(X.toLRS.stalk x).toRing.mul_comm ((X.toLRS.germ X.toLRS.isOpen_univ x trivial).toFun s),
          (X.toLRS.stalk x).toRing.mul_assoc, (X.toLRS.stalk x).toRing.mul_comm inv,
          ← (X.toLRS.stalk x).toRing.mul_assoc]
      exact hinv
    · by_contra hnotU
      exact hsJU y hnotU hy.2
  -- Step 2: Let J be the ideal of A generated by all s such that X_s ⊆ U for some affine open U.
  let Good (s : A.carrier) : Prop :=
    ∃ U, IsAffineOpen X.toLRS U ∧
      ∀ y, principalOpen X.toLRS (fun _ => True) X.toLRS.isOpen_univ s y → U y
  let J : Ideal A := genIdeal A Good
  let M : RMod A := quotMod A J
  have hann : ∀ s : A.carrier, Good s → ∀ m : M.carrier, M.smul s m = M.zero := by
    intro s hs m
    refine Quotient.inductionOn m fun a => @Quotient.sound _ (quotModSetoid A J) _ _ ?_
    show J.mem (A.add (A.mul s a) (A.neg A.zero))
    have hneg0 : A.neg A.zero = A.zero := by
      have h := A.add_left_neg A.zero; rw [r_add_zero] at h; exact h
    rw [hneg0, r_add_zero, A.mul_comm]
    exact J.mul_mem a (genIdeal_subset A Good hs)
  -- On every X_s with Good s, (E.tilde M)(X_s) = 0
  have hvanish : ∀ (s : A.carrier) (_ : Good s)
      (y : ((E.tilde M).toMod.sec (principalOpen X.toLRS (fun _ => True) X.toLRS.isOpen_univ s)
              (principalOpen_isOpen_pf X.toLRS _ X.toLRS.isOpen_univ s)).carrier),
      y = ((E.tilde M).toMod.sec _ (principalOpen_isOpen_pf X.toLRS _ X.toLRS.isOpen_univ s)).zero := by
    intro s hs y
    let hXs := principalOpen_isOpen_pf X.toLRS _ X.toLRS.isOpen_univ s
    have hsmul0 := adj_tilde_annihilate X E M s (hann s hs) _ hXs y
    have hsUnit : IsUnit (X.toLRS.sec _ hXs) ((X.toLRS.res X.toLRS.isOpen_univ hXs (fun _ _ => trivial)).toFun s) := by
      apply isUnit_of_stalk_units X.toLRS hXs
      intro x hx
      rw [X.toLRS.germ_res]
      exact hx.2
    rcases hsUnit with ⟨sinv, hsinv⟩
    have h1 := congrArg (((E.tilde M).toMod.sec _ hXs).smul sinv) hsmul0
    rw [← ((E.tilde M).toMod.sec _ hXs).mul_smul, (X.toLRS.sec _ hXs).mul_comm sinv, hsinv,
        ((E.tilde M).toMod.sec _ hXs).one_smul, rmod_smul_zero] at h1
    exact h1
  -- Since {X_s}_{Good s} covers X, Γ(X, E.tilde M) = 0
  have hGlob0 : ∀ y : (globalSecMod X.toLRS (E.tilde M).toMod).carrier,
      y = (globalSecMod X.toLRS (E.tilde M).toMod).zero := by
    intro y
    apply (E.tilde M).toMod.sheaf_sep X.toLRS.isOpen_univ { s : A.carrier // Good s }
      (fun s => principalOpen X.toLRS (fun _ => True) X.toLRS.isOpen_univ s.1)
      (fun s => principalOpen_isOpen_pf X.toLRS _ X.toLRS.isOpen_univ s.1)
      (fun _ _ _ => trivial)
      (fun x _ => by
        rcases hpoint x with ⟨s, hxs, hgood⟩
        exact ⟨⟨s, hgood⟩, hxs⟩)
    intro s
    have h1 := hvanish s.1 s.2 ((E.tilde M).toMod.res X.toLRS.isOpen_univ
      (principalOpen_isOpen_pf X.toLRS _ X.toLRS.isOpen_univ s.1) (fun _ _ => trivial) y)
    have h2 := hvanish s.1 s.2 ((E.tilde M).toMod.res X.toLRS.isOpen_univ
      (principalOpen_isOpen_pf X.toLRS _ X.toLRS.isOpen_univ s.1) (fun _ _ => trivial)
      (globalSecMod X.toLRS (E.tilde M).toMod).zero)
    exact h1.trans h2.symm
  -- By injectivity of E.unit M, 1 = 0 in M = A / J, so 1 ∈ J!
  have h10 : (@Quotient.mk _ (quotModSetoid A J) A.one) = (@Quotient.mk _ (quotModSetoid A J) A.zero) := by
    apply (E.unit_bij M).1
    exact (hGlob0 _).trans (hGlob0 _).symm
  have h1mem : J.mem A.one := by
    have h := @Quotient.exact _ (quotModSetoid A J) _ _ h10
    have hneg0 : A.neg A.zero = A.zero := by
      have h0 := A.add_left_neg A.zero; rw [r_add_zero] at h0; exact h0
    change J.mem (A.add A.one (A.neg A.zero)) at h
    rw [hneg0, r_add_zero] at h
    exact h
  rcases h1mem with ⟨L, hL, hsum⟩
  exact ⟨L, hsum.symm, hL⟩

end Mo208422Proof

/-- Main solution to MO 208422: if the Stacks Project Tag 01BH adjunction between
    `Mod_{Γ(X, O_X)}` and `QCoh(X)` is an adjoint equivalence, then `X` is affine. -/
theorem OMA.solution : type_of% @OMA.S_mo_208422.main := by
  intro X hEquiv
  rcases Mo208422Proof.exists_affine_principal_cover X hEquiv with ⟨L, hsum, haff⟩
  have hiso : OMA.S_mo_208422.IsLRSIsomorphism (Mo208422Proof.canonicalSpecMap X.toLRS) :=
    Mo208422Proof.affineness_criterion X.toLRS L hsum haff
  have hcan : OMA.S_mo_208422.IsCanonicalSpecMap X.toLRS (Mo208422Proof.canonicalSpecMap X.toLRS) :=
    Mo208422Proof.canonicalSpecMap_isCanonical X.toLRS
  exact ⟨⟨Mo208422Proof.canonicalSpecMap X.toLRS, hcan, hiso⟩,
         fun f hf => Mo208422Proof.isLRSIsomorphism_of_canonical X.toLRS _ f hcan hf hiso⟩
