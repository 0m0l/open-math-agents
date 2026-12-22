import OMAReductions.R_opg_erdos_szekeres_conjecture_R2

/-!
# Balanced triples for the lattice polygon problem

Project the configuration by an integral shear, so that its horizontal
coordinates are distinct. Once these coordinates and the triple signs
are fixed, the constraints on the heights are strict linear inequalities.
A nonempty multiset of signed rows with zero column sums rules them out.
Repetitions encode positive integer multiplicities.

The two remaining problems ask for such certificates on abstract sign
tables. The step only needs tables in which every set just above half
size already contains the preceding polygon. The local restrictions on
the tables come from the three-term bracket identity at a point and
from the same identity with a vertical direction.
-/

namespace OMA.R_opg_erdos_szekeres_conjecture_R2_H2_R2

open Finset OMA.S_opg_erdos_szekeres_conjecture OMA.R_opg_erdos_szekeres_conjecture_R2

/-- Certificates excluding bad tables on seventeen labels. -/
def H1 : Prop :=
  ∀ (I : Type) [DecidableEq I] (S : Finset I), S.card = 17 →
    ∀ (x : I → ℤ) (s : I → I → I → ℤ), Set.InjOn x (S : Set I) →
    let mixed := fun a b c : ℤ => min a (min b c) ≤ 0 ∧ 0 ≤ max a (max b c)
    let good := fun (T : Finset I) (r : ℕ) =>
      ∃ U ⊆ T, U.card = r ∧ ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
        0 ≤ s a b c * s a b d * s a c d * s b c d
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, s b a c = -s a b c ∧ s b c a = s a b c ∧
      (a ≠ b → b ≠ c → a ≠ c → |s a b c| = 1)) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      mixed (s a b c * (x d - x a)) (-s a b d * (x c - x a)) (s a c d * (x b - x a)) ∧
      ∀ e ∈ S, mixed (s a b c * s a d e) (-s a b d * s a c e) (s a b e * s a c d)) →
    ¬ good S 6 →
    ∃ (m : ℕ) (a b c : Fin m → I), 0 < m ∧
      (∀ j, a j ∈ S ∧ b j ∈ S ∧ c j ∈ S ∧ s (a j) (b j) (c j) ≠ 0) ∧
      ∀ i ∈ S, ∑ j : Fin m, s (a j) (b j) (c j) *
        ((if i = a j then x (c j) - x (b j) else 0) +
         (if i = b j then x (a j) - x (c j) else 0) +
         (if i = c j then x (b j) - x (a j) else 0)) = 0

/-- At the next threshold, use the preceding bound on every half-size restriction. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
  ∀ (I : Type) [DecidableEq I] (S : Finset I), S.card = 2 ^ (n - 2) + 1 →
    ∀ (x : I → ℤ) (s : I → I → I → ℤ), Set.InjOn x (S : Set I) →
    let mixed := fun a b c : ℤ => min a (min b c) ≤ 0 ∧ 0 ≤ max a (max b c)
    let good := fun (T : Finset I) (r : ℕ) =>
      ∃ U ⊆ T, U.card = r ∧ ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
        0 ≤ s a b c * s a b d * s a c d * s b c d
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, s b a c = -s a b c ∧ s b c a = s a b c ∧
      (a ≠ b → b ≠ c → a ≠ c → |s a b c| = 1)) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      mixed (s a b c * (x d - x a)) (-s a b d * (x c - x a)) (s a c d * (x b - x a)) ∧
      ∀ e ∈ S, mixed (s a b c * s a d e) (-s a b d * s a c e) (s a b e * s a c d)) →
    (∀ T ⊆ S, T.card = 2 ^ (n - 3) + 1 → good T (n-1)) →
    ¬ good S n →
    ∃ (m : ℕ) (a b c : Fin m → I), 0 < m ∧
      (∀ j, a j ∈ S ∧ b j ∈ S ∧ c j ∈ S ∧ s (a j) (b j) (c j) ≠ 0) ∧
      ∀ i ∈ S, ∑ j : Fin m, s (a j) (b j) (c j) *
        ((if i = a j then x (c j) - x (b j) else 0) +
         (if i = b j then x (a j) - x (c j) else 0) +
         (if i = c j then x (b j) - x (a j) else 0)) = 0

variable {I : Type}

private def det (x y : I → ℤ) (a b c : I) : ℤ :=
  (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)

private def mixed (a b c : ℤ) := min a (min b c) ≤ 0 ∧ 0 ≤ max a (max b c)

private theorem mixed_of_sum {a b c : ℤ} (h : a + b + c = 0) :
    mixed a.sign b.sign c.sign := by
  have aux (z : ℤ) : (z < 0 ∧ z.sign = -1) ∨ (z = 0 ∧ z.sign = 0) ∨ (0 < z ∧ z.sign = 1) := by
    rcases lt_trichotomy z 0 with h | h | h
    · exact .inl ⟨h, Int.sign_eq_neg_one_of_neg h⟩
    · simp [h]
    · exact .inr (.inr ⟨h, Int.sign_eq_one_of_pos h⟩)
  unfold mixed
  have := aux a
  have := aux b
  have := aux c
  omega

private theorem mixed_sign {a b c : ℤ} (h : mixed a.sign b.sign c.sign) :
    mixed a b c := by
  unfold mixed at *
  by_contra hn
  have alt : (0 < a ∧ 0 < b ∧ 0 < c) ∨ (a < 0 ∧ b < 0 ∧ c < 0) := by omega
  rcases alt with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · rw [Int.sign_eq_one_of_pos ha, Int.sign_eq_one_of_pos hb, Int.sign_eq_one_of_pos hc] at h
    omega
  · rw [Int.sign_eq_neg_one_of_neg ha, Int.sign_eq_neg_one_of_neg hb,
      Int.sign_eq_neg_one_of_neg hc] at h
    omega

private theorem local_rules (x y : I → ℤ) (a b c d : I) :
    let s := fun u v w => (det x y u v w).sign
    mixed (s a b c * (x d - x a)) (-s a b d * (x c - x a)) (s a c d * (x b - x a)) ∧
    ∀ e : I, mixed (s a b c * s a d e) (-s a b d * s a c e) (s a b e * s a c d) := by
  dsimp only
  constructor
  · have h := mixed_of_sum (show det x y a b c * (x d - x a) +
        -det x y a b d * (x c - x a) + det x y a c d * (x b - x a) = 0 by unfold det; ring)
    apply mixed_sign
    simpa only [Int.sign_mul, Int.sign_neg, Int.sign_sign] using h
  · intro e
    have h := mixed_of_sum (show det x y a b c * det x y a d e +
        -det x y a b d * det x y a c e + det x y a b e * det x y a c d = 0 by unfold det; ring)
    apply mixed_sign
    simpa only [Int.sign_mul, Int.sign_neg, Int.sign_sign] using h

variable [DecidableEq I]

private theorem obstruction (S : Finset I) (x y : I → ℤ)
    (m : ℕ) (a b c : Fin m → I) (hm : 0 < m)
    (mem : ∀ j, a j ∈ S ∧ b j ∈ S ∧ c j ∈ S ∧ (det x y (a j) (b j) (c j)).sign ≠ 0)
    (bal : ∀ i ∈ S, ∑ j : Fin m, (det x y (a j) (b j) (c j)).sign *
        ((if i = a j then x (c j) - x (b j) else 0) +
         (if i = b j then x (a j) - x (c j) else 0) +
         (if i = c j then x (b j) - x (a j) else 0)) = 0) : False := by
  let row := fun (j : Fin m) (i : I) => (det x y (a j) (b j) (c j)).sign *
        ((if i = a j then x (c j) - x (b j) else 0) +
         (if i = b j then x (a j) - x (c j) else 0) +
         (if i = c j then x (b j) - x (a j) else 0))
  have dot (j : Fin m) : 0 < ∑ i ∈ S, row j i * y i := by
    obtain ⟨ha,hb,hc,hn⟩ := mem j
    have eq : (∑ i ∈ S, row j i * y i) =
        (det x y (a j) (b j) (c j)).sign * det x y (a j) (b j) (c j) := by
      simp only [row, mul_assoc, add_mul, ite_mul, zero_mul, ← Finset.mul_sum,
        sum_add_distrib, sum_ite_eq', ha, hb, hc, if_true]
      unfold det
      ring
    rw [eq]
    rcases lt_trichotomy (det x y (a j) (b j) (c j)) 0 with h | h | h
    · simpa [Int.sign_eq_neg_one_of_neg h] using h
    · simp [h] at hn
    · simpa [Int.sign_eq_one_of_pos h] using h
  have positive := sum_pos (fun j _ => dot j) (show (univ : Finset (Fin m)).Nonempty from
    ⟨⟨0,hm⟩, mem_univ _⟩)
  rw [sum_comm] at positive
  apply (ne_of_gt positive)
  refine sum_eq_zero fun i hi => ?_
  rw [← sum_mul, show ∑ j, row j i = 0 from bal i hi, zero_mul]

omit [DecidableEq I] in
private theorem alternating (x y : I → ℤ) (S : Finset I)
    (gp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → det x y a b c ≠ 0) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (det x y b a c).sign = -(det x y a b c).sign ∧
      (det x y b c a).sign = (det x y a b c).sign ∧
      (a ≠ b → b ≠ c → a ≠ c → |(det x y a b c).sign| = 1) := by
  intro a ha b hb c hc
  rw [show det x y b a c = -det x y a b c by unfold det; ring,
    show det x y b c a = det x y a b c by unfold det; ring, Int.sign_neg]
  refine ⟨rfl, rfl, ?_⟩
  intro ab bc ac
  rcases lt_or_gt_of_ne (gp a ha b hb c hc ab bc ac) with h | h
  · simp [Int.sign_eq_neg_one_of_neg h]
  · simp [Int.sign_eq_one_of_pos h]

private def Good (s : I → I → I → ℤ) (T : Finset I) (r : ℕ) : Prop :=
  ∃ U ⊆ T, U.card = r ∧ ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
    0 ≤ s a b c * s a b d * s a c d * s b c d

private theorem induction_step (base : H1) (step : H2) (x y : I → ℤ) (n : ℕ) (hn : 6 ≤ n)
    (S : Finset I) (size : S.card = 2 ^ (n - 2) + 1) (inj : Set.InjOn x (S : Set I))
    (gp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → det x y a b c ≠ 0) :
    Good (fun a b c => (det x y a b c).sign) S n := by
  induction n, hn using Nat.le_induction generalizing S with
  | base =>
    by_contra bad
    obtain ⟨m,a,b,c,hm,hmem,hbal⟩ := base I S size x _ inj (alternating x y S gp)
      (fun a _ b _ c _ d _ => ⟨(local_rules x y a b c d).1,
        fun e _ => (local_rules x y a b c d).2 e⟩) bad
    exact obstruction S x y m a b c hm hmem hbal
  | succ n hn ih =>
    by_contra bad
    have prev (T : Finset I) (sub : T ⊆ S) (ht : T.card = 2 ^ (n + 1 - 3) + 1) :
        Good (fun a b c => (det x y a b c).sign) T (n + 1 - 1) := by
      rw [show n + 1 - 3 = n - 2 by omega] at ht
      exact ih T ht (inj.mono sub) (fun a ha b hb c hc => gp a (sub ha) b (sub hb) c (sub hc))
    obtain ⟨m,a,b,c,hm,hmem,hbal⟩ := step (n+1) (by omega) I S size x _ inj
      (alternating x y S gp) (fun a _ b _ c _ d _ => ⟨(local_rules x y a b c d).1,
        fun e _ => (local_rules x y a b c d).2 e⟩) prev bad
    exact obstruction S x y m a b c hm hmem hbal

private abbrev Pt := EuclideanSpace ℝ (Fin 2)
private def D (a b c : Pt) := (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)
private def Q (a b c d : Pt) := D a b c * D a b d * D a c d * D b c d

private theorem shear (S : Finset Pt) (grid : ∀ a ∈ S, ∀ i, ∃ z : ℤ, a i = z) :
    ∃ x y : Pt → ℤ, Set.InjOn x (S : Set Pt) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (det x y a b c : ℝ) = D a b c := by
  classical
  let h := fun (a : Pt) (i : Fin 2) => ⌊a i⌋
  have val (a : Pt) (ha : a ∈ S) (i : Fin 2) : (h a i : ℝ) = a i := by
    obtain ⟨z,hz⟩ := grid a ha i
    simp [h,hz]
  let forbidden := fun p : Pt × Pt => (h p.2 0 - h p.1 0) / (h p.1 1 - h p.2 1)
  obtain ⟨t,ht⟩ := Finset.exists_notMem ((S ×ˢ S).image forbidden)
  let x := fun a => h a 0 + t * h a 1
  let y := fun a => h a 1
  refine ⟨x, y, ?_, ?_⟩
  · intro a ha b hb eq
    change h a 0 + t * h a 1 = h b 0 + t * h b 1 at eq
    by_cases hh : h a 1 = h b 1
    · rw [hh] at eq
      have he := add_right_cancel eq
      ext i
      rw [← val a ha i, ← val b hb i]
      fin_cases i
      · exact congrArg (fun z : ℤ => (z : ℝ)) he
      · exact congrArg (fun z : ℤ => (z : ℝ)) hh
    exfalso
    apply ht
    refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, ?_⟩
    change (h b 0 - h a 0) / (h a 1 - h b 1) = t
    rw [show h b 0 - h a 0 = t * (h a 1 - h b 1) by linarith]
    exact Int.mul_ediv_cancel _ (sub_ne_zero.mpr hh)
  · intro a ha b hb c hc
    simp only [det, D, x, y, Int.cast_sub, Int.cast_add, Int.cast_mul, val a ha, val b hb, val c hc]
    ring


theorem main : H1 → H2 → OMA.R_opg_erdos_szekeres_conjecture_R2.H2 := by
  classical
  intro base step n hn Z gp grid size
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq size
  obtain ⟨x,y,inj,he⟩ := shear S (fun a ha => grid a (sub ha))
  have nz (a : Pt) (ha : a ∈ S) (b : Pt) (hb : b ∈ S) (c : Pt) (hc : c ∈ S)
      (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : det x y a b c ≠ 0 := by
    have ne := orient_ne (orient := D) (fun _ _ _ => rfl) ab
      (gp a (sub ha) b (sub hb) c (sub hc) ab bc ac)
    rw [← he a ha b hb c hc] at ne
    exact fun h => ne (by rw [h, Int.cast_zero])
  obtain ⟨U,us,cu,ok⟩ := induction_step base step x y n hn S card inj nz
  refine ⟨U, us.trans sub, cu, ?_⟩
  intro V vu cv
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp cv
  have ha : a ∈ U := vu (by simp)
  have hb : b ∈ U := vu (by simp)
  have hc : c ∈ U := vu (by simp)
  have hd : d ∈ U := vu (by simp)
  have sign := ok a ha b hb c hc d hd
  rw [← Int.sign_mul, ← Int.sign_mul, ← Int.sign_mul] at sign
  have ne := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (nz a (us ha) b (us hb) c (us hc) ab bc ac)
    (nz a (us ha) b (us hb) d (us hd) ab bd ad))
    (nz a (us ha) c (us hc) d (us hd) ac cd ad))
    (nz b (us hb) c (us hc) d (us hd) bc cd bd)
  rcases lt_or_gt_of_ne ne with neg | pos
  · rw [Int.sign_eq_neg_one_of_neg neg] at sign
    omega
  apply convex_four (orient := D) (quad := Q) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  unfold Q
  rw [← he a (us ha) b (us hb) c (us hc), ← he a (us ha) b (us hb) d (us hd),
    ← he a (us ha) c (us hc) d (us hd), ← he b (us hb) c (us hc) d (us hd)]
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, Int.cast_pos]
  exact pos

end OMA.R_opg_erdos_szekeres_conjecture_R2_H2_R2
