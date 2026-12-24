import OMAStatements.S_mo_301151
import Mathlib

open OMA.S_mo_301151
namespace FujikiProof

lemma coeff (n k : ℕ) (e : Fin n → Fin 3) :
    (denomFact e : ℤ) * symSumPow n k e =
      if degExp e = k then (natFact k : ℤ) else 0 := by
  induction k generalizing e with
  | zero =>
    by_cases h : ∀ i, e i = 0
    · simp [symSumPow, h, degExp, denomFact, natFact]
    · have hd : degExp e ≠ 0 := by
        intro he
        apply h
        intro i
        exact Fin.ext ((Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => Nat.zero_le (e j).val)).mp he i (Finset.mem_univ i))
      simp [symSumPow, h, hd]
  | succ k ih =>
    rw [symSumPow, mulSymSum, Finset.mul_sum]
    trans ∑ i : Fin n, ((e i).val : ℤ) *
      (if degExp e = k + 1 then (natFact k : ℤ) else 0)
    · apply Finset.sum_congr rfl
      intro i _
      unfold mulVar
      split
      · rename_i h
        simp [h]
      · rename_i h
        let d : Fin n → Fin 3 := fun j =>
          if j = i then ⟨(e i).val - 1, by omega⟩ else e j
        have di : (d i).val = (e i).val - 1 := by simp [d]
        have dj (j) (hj : j ∈ Finset.univ.erase i) : d j = e j :=
          if_neg (Finset.mem_erase.mp hj).1
        have hd : degExp e = degExp d + 1 := by
          unfold degExp
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun j => (d j).val) (Finset.mem_univ i),
            Finset.sum_congr (s₁ := Finset.univ.erase i) rfl
              (fun j hj => congrArg Fin.val (dj j hj))]
          omega
        have hf : denomFact e = (e i).val * denomFact d := by
          unfold denomFact
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => natFact (d j).val) (Finset.mem_univ i),
            Finset.prod_congr (s₁ := Finset.univ.erase i) rfl
              (fun j hj => congrArg (fun x : Fin 3 => natFact x.val) (dj j hj)),
            ← mul_assoc, di]
          congr 1
          simpa [Nat.sub_add_cancel (show 1 ≤ (e i).val by omega)] using
            natFact.eq_2 ((e i).val - 1)
        change (denomFact e : ℤ) * symSumPow n k d = _
        rw [hf, Nat.cast_mul, mul_assoc, ih, hd]
        simp
    · rw [← Finset.sum_mul, ← Nat.cast_sum]
      change (degExp e : ℤ) * _ = _
      split <;> simp_all only [natFact, Nat.cast_mul, mul_zero]

lemma constants (n : ℕ) : 2 ^ n * natFact n * fujikiConst n = natFact (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, natFact.eq_2 (2*n+1), natFact.eq_2 (2*n), ← ih,
      natFact.eq_2 n, fujikiConst, pow_succ]
    ring

lemma top (n : ℕ) : symSumPow n (2*n) (topExp n) =
    (natFact n : ℤ) * (fujikiConst n : ℤ) := by
  have h := coeff n (2*n) (topExp n)
  have hd : degExp (topExp n) = 2*n := by simp [degExp, topExp, mul_comm]
  have hf : denomFact (topExp n) = 2^n := by simp [denomFact, topExp, natFact]
  rw [hd, if_pos rfl, hf, ← constants, Nat.cast_mul, Nat.cast_mul, mul_assoc] at h
  exact mul_left_cancel₀ (by positivity) h

lemma pos (n : ℕ) : 0 < natFact n ∧ 0 < fujikiConst n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,b⟩ := ih
    rw [natFact, fujikiConst]
    constructor <;> positivity

lemma above (A B C : ℤ) (n d : ℕ) (h : 2*n < d) :
    quadPow A B C n d = 0 := by
  induction n generalizing d with
  | zero => simp [quadPow, show d ≠ 0 by omega]
  | succ n ih =>
    match d with
    | 0 | 1 => omega
    | d+2 =>
      rw [quadPow, mulQuad, ih d (by omega), ih (d+1) (by omega),
        ih (d+2) (by omega)]
      ring

lemma quad (n : ℕ) (A B C : ℤ) :
    quadPow A B C n (2*n) = A^n ∧
    (1 ≤ n → quadPow A B C n (2*n-1) = 2*(n : ℤ)*A^(n-1)*B) := by
  induction n with
  | zero => simp [quadPow]
  | succ n ih =>
    constructor
    · rw [Nat.mul_succ, quadPow, mulQuad, ih.1, above _ _ _ n (2*n+1) (by omega),
        above _ _ _ n (2*n+2) (by omega), pow_succ]
      ring
    · intro _
      by_cases hn : n = 0
      · subst n
        norm_num [quadPow, mulQuad]
      rw [show 2*(n+1)-1 = (2*n-1)+2 by omega, quadPow, mulQuad,
        show 2*n-1+1 = 2*n by omega, ih.1, ih.2 (by omega),
        above _ _ _ n (2*n-1+2) (by omega), Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, show A^n = A^(n-1)*A by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring

lemma rightAdd {P : Type} [AddCommGroup P] {q : P → P → ℤ}
    (h : IsSymmBilinear q) (x y z : P) : q x (y+z) = q x y + q x z := by
  rw [h.1, h.2, h.1 y, h.1 z]

lemma agree {P : Type} [AddCommGroup P] (n : ℕ) (hn : 1 ≤ n)
    (I q : P → P → ℤ) (hi : IsSymmBilinear I) (hq : IsSymmBilinear q)
    (hp : ∀ L, q L L ^ n = I L L ^ n)
    (H : P) (a : 0 < I H H) (b : 0 < q H H) (x y : P) : q x y = I x y := by
  have hh := (pow_left_inj₀ b.le a.le (by omega : n ≠ 0)).mp (hp H)
  have sign (L : P) : q L L = I L L ∨ q L L = -I L L := by
    apply abs_eq_abs.mp
    apply (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) (by omega : n ≠ 0)).mp
    rw [← abs_pow, ← abs_pow, hp]
  have diag (L : P) : q L L = I L L := by
    have s := sign L
    have t := sign (L+H)
    have u := sign (L+H+H)
    have v := sign (L+H+H+H)
    simp only [hi.2, hq.2, rightAdd hi, rightAdd hq, hh] at t u v
    omega
  have d := diag (x+y)
  rw [hi.2, hq.2, rightAdd hi, rightAdd hi, rightAdd hq, rightAdd hq,
    diag x, diag y, hi.1 y x, hq.1 y x] at d
  omega

end FujikiProof

open FujikiProof

theorem OMA.solution : type_of% @OMA.S_mo_301151.main := by
  refine ⟨coeff, fun n => ⟨constants n, top n⟩, ?_, quad, ?_⟩
  · intro P inst n hn I q hi hq hf ha
    obtain ⟨H,a,b⟩ := ha
    apply agree n hn I q hi hq _ H a b
    intro L
    obtain ⟨p,r⟩ := pos n
    have h := hf L
    rw [top, ← mul_assoc] at h
    exact mul_left_cancel₀ (by positivity) h
  · intro P Q instP instQ n hn ι q E δ add he hq ha hv L
    obtain ⟨H,hH⟩ := ha
    have van (x : P) : q (ι x) (ι x) = 0 ∨ q (ι x) E = 0 := by
      by_cases h : q (ι x) (ι x) = 0
      · exact Or.inl h
      right
      have v := hv x
      rw [(quad n _ _ _).2 hn] at v
      have p := (pos n).2
      have pn : (0 : ℤ) < n := by exact_mod_cast hn
      have w := (mul_eq_zero.mp v).resolve_left (by positivity)
      exact (mul_eq_zero.mp w).resolve_left
        (mul_ne_zero (by positivity) (pow_ne_zero _ h))
    have z := (van H).resolve_left hH.ne'
    have l := van L
    have t := van (L+H)
    have u := van (L+H+H)
    simp only [add, hq.2, rightAdd hq, z] at t u
    have e : q (ι L) E = 0 := by omega
    refine ⟨e, ?_⟩
    rw [he, rightAdd hq] at e
    omega
