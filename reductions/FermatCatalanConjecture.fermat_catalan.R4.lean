import FormalConjectures.Wikipedia.FermatCatalanConjecture
import Mathlib

/-!
A restricted abc criterion for Fermat–Catalan. Use the two endpoint exponents
42/41 and 12/11, with strict inequality even on the boundary signatures
(2,3,7) and (3,3,4). Only triples of powerful numbers are needed.

Compare the 43/42 bound with a multiplicative constant in M. Prizmic's
FermatCatalan.lean (Zenodo 25134529). The two hypotheses here are restrictions
of the finite-exceptions statement OAI.NumberTheory.ABC.abc in openai/math,
commit 0a7d702. No external theorem is assumed outside the displayed premises.
-/
namespace OMA.R_FermatCatalanConjecture_fermat_catalan_R4

private lemma recip {m k : ℕ} (hk : 0 < k) (hm : k ≤ m) :
    1 / (m : ℝ) ≤ 1 / (k : ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hm)

private lemma sorted {i j k : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (h : 1 / (i : ℝ) + 1 / j + 1 / k < 1) :
    1 / (i : ℝ) + 1 / j + 1 / k ≤ 41/42 ∧
    (3 ≤ i → 1 / (i : ℝ) + 1 / j + 1 / k ≤ 11/12) := by
  by_cases hi3 : 3 ≤ i
  · have hk4 : 4 ≤ k := by
      by_contra! bad
      rw [show i = 3 by omega, show j = 3 by omega, show k = 3 by omega] at h
      norm_num at h
    have u := recip (by decide : 0 < 3) hi3
    have v := recip (by decide : 0 < 3) (hi3.trans hij)
    have w := recip (by decide : 0 < 4) hk4
    norm_num at u v w ⊢
    constructor
    · linarith
    · intro; linarith
  refine ⟨?_, fun hi' => (hi3 hi').elim⟩
  rw [show i = 2 by omega] at h ⊢
  have hj3 : 3 ≤ j := by
    by_contra! low
    rw [show j = 2 by omega] at h
    norm_num at h
    linarith [show (0:ℝ) ≤ (k : ℝ)⁻¹ by positivity]
  by_cases hj : j = 3
  · have hk7 : 7 ≤ k := by
      by_contra! low
      rw [hj] at h
      have v := recip (by omega : 0 < k) (show k ≤ 6 by omega)
      norm_num at h v
      linarith
    rw [hj]
    have v := recip (by decide : 0 < 7) hk7
    norm_num at v ⊢
    linarith
  have hk5 : 5 ≤ k := by
    by_contra! low
    rw [show j = 4 by omega, show k = 4 by omega] at h
    norm_num at h
  have u := recip (by decide : 0 < 4) (show 4 ≤ j by omega)
  have v := recip (by decide : 0 < 5) hk5
  norm_num at u v ⊢
  linarith

private lemma gap {i j k : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (h : 1 / (i : ℝ) + 1 / j + 1 / k < 1) :
    1 / (i : ℝ) + 1 / j + 1 / k ≤ 41/42 ∧
    (3 ≤ i → 3 ≤ j → 3 ≤ k → 1 / (i : ℝ) + 1 / j + 1 / k ≤ 11/12) := by
  have run {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
      (he : 1 / (i : ℝ) + 1 / j + 1 / k = 1 / (a : ℝ) + 1 / b + 1 / c)
      (hs : 3 ≤ i → 3 ≤ j → 3 ≤ k → 3 ≤ a) :
      1 / (i : ℝ) + 1 / j + 1 / k ≤ 41/42 ∧
      (3 ≤ i → 3 ≤ j → 3 ≤ k → 1 / (i : ℝ) + 1 / j + 1 / k ≤ 11/12) := by
    rw [he] at h
    exact And.intro (he.le.trans (sorted ha hab hbc h).1)
      (fun x y z => he.le.trans ((sorted ha hab hbc h).2 (hs x y z)))
  rcases le_total i j with ij | ji
  · rcases le_total j k with jk | kj
    · exact run hi ij jk rfl (by omega)
    rcases le_total i k with ik | ki
    · exact run hi ik kj (by ring) (by omega)
    · exact run hk ki ij (by ring) (by omega)
  rcases le_total i k with ik | ki
  · exact run hj ji ik (by ring) (by omega)
  rcases le_total j k with jk | kj
  · exact run hj jk ki (by ring) (by omega)
  · exact run hk kj ji (by ring) (by omega)

private lemma powerful_pow (x n : ℕ) (hn : 2 ≤ n) : ∀ p : ℕ, p.Prime → p ∣ x^n → p^2 ∣ x^n := by
  intro p hp hd
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2).trans (pow_dvd_pow x hn)

private lemma root_lt {x m C : ℕ} (hm : 0 < m) (h : x^m < C) :
    (x:ℝ) < (C:ℝ) ^ (1/(m:ℝ)) := by
  have e := Real.rpow_lt_rpow (show (0:ℝ) ≤ (x:ℝ)^m by positivity)
    (show (x:ℝ)^m < (C:ℝ) by exact_mod_cast h) (show 0 < 1/(m:ℝ) by positivity)
  simpa only [one_div, Real.pow_rpow_inv_natCast (show 0 ≤ (x:ℝ) by positivity) hm.ne'] using e

private lemma criterion {a b c i j k : ℕ} {q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (cop : a.Coprime b) (eqn : a^i+b^j=c^k)
    (hq : 0 < q) (h : (1/(i:ℝ)+1/j+1/k)*q ≤ 1) :
    0 < (a^i) ∧ 0 < (b^j) ∧ 0 < (c^k) ∧ (a^i).Coprime (b^j) ∧ (a^i)+(b^j)=(c^k) ∧
    (∀ p : ℕ, p.Prime → p ∣ (a^i) → p^2 ∣ (a^i)) ∧
    (∀ p : ℕ, p.Prime → p ∣ (b^j) → p^2 ∣ (b^j)) ∧
    (∀ p : ℕ, p.Prime → p ∣ (c^k) → p^2 ∣ (c^k)) ∧
    ((((a^i)*(b^j)*(c^k)).primeFactors.prod id : ℕ) : ℝ) ^ q < ((c^k : ℕ) : ℝ) := by
  have hp := pow_pos ha i
  have hr := pow_pos hb j
  have ht := pow_pos hc k
  refine ⟨hp,hr,ht,(cop.pow_left i).pow_right j,eqn,
    powerful_pow _ _ hi,powerful_pow _ _ hj,powerful_pow _ _ hk,?_⟩
  have rad : (a^i*b^j*c^k).primeFactors.prod id ≤ a*b*c := by
    rw [Nat.primeFactors_mul (mul_pos hp hr).ne' ht.ne',
      Nat.primeFactors_mul hp.ne' hr.ne', Nat.primeFactors_pow a (by omega),
      Nat.primeFactors_pow b (by omega), Nat.primeFactors_pow c (by omega),
      ← Nat.primeFactors_mul ha.ne' hb.ne',
      ← Nat.primeFactors_mul (mul_pos ha hb).ne' hc.ne']
    exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  let C : ℝ := ↑(c^k)
  have C1 : 1 ≤ C := by dsimp [C]; exact_mod_cast (show 1 ≤ c^k from ht)
  have C0 := zero_lt_one.trans_le C1
  have u : (a:ℝ) < C^(1/(i:ℝ)) := root_lt (by omega) (by omega)
  have v : (b:ℝ) < C^(1/(j:ℝ)) := root_lt (by omega) (by omega)
  have w : (c:ℝ) = C^(1/(k:ℝ)) := by
    dsimp [C]
    rw [Nat.cast_pow, one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  have prod : ((a*b*c:ℕ):ℝ) < C ^ (1/(i:ℝ)+1/j+1/k) := by
    rw [Nat.cast_mul, Nat.cast_mul, Real.rpow_add C0, Real.rpow_add C0, ← w]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg u v.le (by positivity)
      (by positivity)) (by positivity)
  have raw := lt_of_le_of_lt (Nat.cast_le.mpr rad) prod
  have r := Real.rpow_lt_rpow (by positivity) raw hq
  rw [← Real.rpow_mul C0.le] at r
  exact r.trans_le ((Real.rpow_le_rpow_of_exponent_le C1 h).trans_eq (Real.rpow_one C))

def H1 : Prop :=
  {(a,b,c) : ℕ × ℕ × ℕ | (∃ z : ℕ, a = z^2 ∨ b = z^2 ∨ c = z^2) ∧
    0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧ a+b=c ∧
    (∀ p : ℕ, p.Prime → p ∣ a → p^2 ∣ a) ∧
    (∀ p : ℕ, p.Prime → p ∣ b → p^2 ∣ b) ∧
    (∀ p : ℕ, p.Prime → p ∣ c → p^2 ∣ c) ∧
    (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (42/41:ℝ) < c}.Finite

def H2 : Prop :=
  {(a,b,c) : ℕ × ℕ × ℕ | ¬ (∃ z : ℕ, a = z^2 ∨ b = z^2 ∨ c = z^2) ∧
    0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧ a+b=c ∧
    (∀ p : ℕ, p.Prime → p ∣ a → p^2 ∣ a) ∧
    (∀ p : ℕ, p.Prime → p ∣ b → p^2 ∣ b) ∧
    (∀ p : ℕ, p.Prime → p ∣ c → p^2 ∣ c) ∧
    (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (12/11:ℝ) < c}.Finite

theorem main : H1 → H2 → type_of% @FermatCatalanConjecture.fermat_catalan := by
  intro square other
  apply (Set.Finite.union square other).subset
  rintro _ ⟨f,⟨pos,cop,eqn,h⟩,rfl⟩
  have window : Finset.Icc (3:Fin 6) 5 = {3,4,5} := by decide
  have sum : 1/(f 3:ℝ)+1/f 4+1/f 5 < 1 := by simpa [window,add_assoc] using h
  have bound (i : Fin 6) (hmem : i ∈ Finset.Icc (3:Fin 6) 5) : 2 ≤ f i := by
    have small := (Finset.single_le_sum (f := fun j => 1/(f j:ℝ))
      (fun _ _ => by positivity) hmem).trans_lt h
    by_contra! low
    have := pos i
    rw [show f i = 1 by omega] at small
    norm_num at small
  have hi := bound 3 (by decide)
  have hj := bound 4 (by decide)
  have hk := bound 5 (by decide)
  have ab : (f 0).Coprime (f 1) :=
    cop (by simp : (0:Fin 6) ∈ _) (by simp : (1:Fin 6) ∈ _) (by decide : (0:Fin 6) ≠ 1)
  have test := @criterion (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
  have g := gap hi hj hk sum
  by_cases sq : (∃ z : ℕ, f 0^f 3 = z^2 ∨ f 1^f 4 = z^2 ∨ f 2^f 5 = z^2)
  · left
    exact ⟨sq,@test (42/41) (pos _) (pos _) (pos _) hi hj hk ab eqn (by norm_num)
      (by linarith only [g.1])⟩
  right
  have ni : f 3 ≠ 2 := fun e => sq ⟨f 0,Or.inl (by rw [e])⟩
  have nj : f 4 ≠ 2 := fun e => sq ⟨f 1,Or.inr (Or.inl (by rw [e]))⟩
  have nk : f 5 ≠ 2 := fun e => sq ⟨f 2,Or.inr (Or.inr (by rw [e]))⟩
  have t := g.2 (by omega) (by omega) (by omega)
  exact ⟨sq,@test (12/11) (pos _) (pos _) (pos _) hi hj hk ab eqn (by norm_num)
    (by linarith only [t])⟩

end OMA.R_FermatCatalanConjecture_fermat_catalan_R4
