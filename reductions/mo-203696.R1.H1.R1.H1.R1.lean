import OMAReductions.R_mo_203696_R1_H1_R1
-- Credit: @bravehon8690
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

open Finset AddChar ZMod ComplexConjugate

namespace OMA.R_mo_203696_R1_H1_R1_H1_R1
variable {q : ℕ} [NeZero q]

lemma parse (h : ZMod q → ℝ) :
    ∑ r : ZMod q, ‖∑ x, (h x : ℂ) * stdAddChar (x*r)‖^2 = (q : ℝ) * ∑ x, h x^2 := by
  apply Complex.ofReal_inj.mp
  have orth (x y : ZMod q) :
      (∑ r, stdAddChar ((x-y)*r)) = if x = y then (q:ℂ) else 0 := by
    split_ifs with e
    · simp [e, ZMod.card]
    · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar q (sub_ne_zero.mpr e))
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum, map_mul,
    Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, sum_mul_sum]
  have term (x y r : ZMod q) :
      (h x : ℂ) * stdAddChar (x*r) * ((h y : ℂ) * stdAddChar (-(y*r))) =
        (h x : ℂ) * h y * stdAddChar ((x-y)*r) := by
    rw [sub_mul, sub_eq_add_neg, map_add_eq_mul]
    ring
  simp only [term]
  rw [sum_comm, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, orth]
  simp [mul_ite, pow_two]
  ring

lemma product (f g : ZMod q → ℝ) (r : ZMod q) :
    (∑ x, ((∑ a, f a * g (x-a) : ℝ) : ℂ) * stdAddChar (x*r)) =
    (∑ a, (f a : ℂ) * stdAddChar (a*r)) * (∑ b, (g b : ℂ) * stdAddChar (b*r)) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun x => ?_
  have hx : stdAddChar (x*r) = stdAddChar (a*r) * stdAddChar ((x-a)*r) := by
    rw [← map_add_eq_mul, ← add_mul, add_sub_cancel]
  rw [hx]
  simp only [Equiv.subRight_apply]
  ring

lemma majority (S : Finset (ZMod q)) (h : ZMod q → ℝ)
    (hs : ∀ x, h x ≠ 0 → x ∈ S) (one : ∑ x, h x = 1)
    (small : ∑ r : ZMod q, ‖∑ x, (h x : ℂ) * stdAddChar (x*r)‖^2 < 2) :
    q < 2*S.card := by
  have he : ∑ x ∈ S, h x = 1 := by
    rw [← one]
    exact sum_subset (subset_univ _) fun x _ hx => Classical.byContradiction fun e => hx (hs x e)
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) h
  simp [he] at hcs
  have lt := sum_le_sum_of_subset_of_nonneg (subset_univ S) (f:=fun x => h x ^ 2)
    (fun x _ _ => sq_nonneg _)
  have e : 1 ≤ (S.card:ℝ) * ∑ x, h x ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left lt (Nat.cast_nonneg _))
  rw [parse] at small
  have hp : 0 < (S.card:ℝ) := by
    by_contra! h'
    have : (S.card:ℝ) = 0 := le_antisymm h' (by positivity)
    norm_num [this] at e
  have hq := mul_lt_mul_of_pos_left small hp
  have hh := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) q)
  have : (q:ℝ) < 2*S.card := by nlinarith
  exact_mod_cast this

lemma char_bound (f : ZMod q → ℝ) (pos : ∀ x, 0 ≤ f x) (one : ∑ x, f x = 1)
    (r : ZMod q) : ‖∑ x, (f x : ℂ) * stdAddChar (x*r)‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  simpa [norm_mul, norm_apply, Real.norm_eq_abs, abs_of_nonneg (pos _)] using one.le

lemma combine (T : ℕ) (S : Finset (ZMod q)) (f g : ZMod q → ℝ)
    (fs : ∀ x, 0 ≤ f x) (fo : ∑ x, f x = 1)
    (gs : ∀ x, 0 ≤ g x) (go : ∑ x, g x = 1)
    (supp : ∀ a b, f a ≠ 0 → g b ≠ 0 → a+b ∈ S)
    (hi : (∑ r ∈ univ.erase (0:ZMod q) with T^14 < q / Nat.gcd r.val q,
        ‖∑ x, (f x : ℂ) * stdAddChar (x*r)‖^2) ≤ 1/4)
    (lo : (∑ r ∈ univ.erase (0:ZMod q) with ¬ T^14 < q / Nat.gcd r.val q,
        ‖∑ x, (g x : ℂ) * stdAddChar (x*r)‖^2) ≤ 1/2) :
    q < 2*S.card := by
  let h := fun x => ∑ a, f a * g (x-a)
  have one : ∑ x, h x = 1 := by
    unfold h
    rw [sum_comm]
    simp_rw [← mul_sum]
    have he (a : ZMod q) : ∑ x, g (x-a) = 1 := ((Equiv.subRight a).sum_comp g).trans go
    simpa [he] using fo
  apply majority S h _ one
  · let F := fun r : ZMod q => ‖∑ x, (f x : ℂ) * stdAddChar (x*r)‖^2
    let G := fun r : ZMod q => ‖∑ x, (g x : ℂ) * stdAddChar (x*r)‖^2
    let H := fun r : ZMod q => ‖∑ x, (h x : ℂ) * stdAddChar (x*r)‖^2
    have prod (r) : H r = F r * G r := by
      unfold H h F G
      rw [product,norm_mul,mul_pow]
    have e0 : H 0 = 1 := by simp [H,← Complex.ofReal_sum,one]
    have e1 (r) : H r ≤ F r := by
      rw [prod]
      exact mul_le_of_le_one_right (sq_nonneg _) (by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (char_bound g gs go r) 2)
    have e2 (r) : H r ≤ G r := by
      rw [prod]
      exact mul_le_of_le_one_left (sq_nonneg _) (by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (char_bound f fs fo r) 2)
    change ∑ r, H r < 2
    rw [← sum_erase_add univ H (mem_univ 0), e0,
      ← sum_filter_add_sum_filter_not _ (fun r : ZMod q => T^14 < q / Nat.gcd r.val q)]
    have hi' := (sum_le_sum (s := (univ.erase (0:ZMod q)).filter
      (fun r => T^14 < q / Nat.gcd r.val q)) (fun i _ => e1 i)).trans hi
    have lo' := (sum_le_sum (s := (univ.erase (0:ZMod q)).filter
      (fun r => ¬ T^14 < q / Nat.gcd r.val q)) (fun i _ => e2 i)).trans lo
    linarith
  · intro x hx
    obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp ha
    simpa using supp a (x-a) h1 h2

/-- Large reduced denominators. With Q=T^16, take the first digits up to
3^j just above Q^2. The large sieve for the distinct reduced fractions
has scale O(T^32/2^j), and each denominator > T^14 repeats at most T^2
times. Since 2^8 > 3^5 the product is O(T^14). Compare Eberhard and
Varju, https://arxiv.org/abs/2003.08117. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ T ≥ N, ∀ k : ℕ, T^32 ≤ 3^(k/2) →
    ∃ E : Finset ℕ, 2*E.card ≤ T^15 ∧
      ∀ (m : ℕ) [NeZero m], m ≤ T^16 → Nat.Coprime 3 m → m ∉ E →
      ∃ f : ZMod m → ℝ, (∀ x, 0 ≤ f x) ∧ (∑ x, f x) = 1 ∧
      (∀ x, f x ≠ 0 → ∃ s : Finset (Fin k), (∀ i ∈ s, i.val < k/2) ∧
        x = ∑ i : Fin k, if i ∈ s then (3 : ZMod m)^i.val else 0) ∧
      (∑ r ∈ univ.erase (0:ZMod m) with T^14 < m / Nat.gcd r.val m,
        ‖∑ x, (f x : ℂ) * stdAddChar (x*r)‖^2) ≤ 1/4

/-- Small reduced denominators. Allow a correlated distribution on
the remaining digits. This is the unresolved part for composite moduli. -/
def H2 : Prop :=
  ∃ a N : ℕ, ∀ T ≥ N, ∃ k : ℕ, T^32 ≤ 3^(k/2) ∧ 3^k ≤ T^a ∧
    ∃ E : Finset ℕ, 2*E.card ≤ T^15 ∧
      ∀ (m : ℕ) [NeZero m], m ≤ T^16 → Nat.Coprime 3 m → m ∉ E →
      ∃ g : ZMod m → ℝ, (∀ x, 0 ≤ g x) ∧ (∑ x, g x) = 1 ∧
      (∀ x, g x ≠ 0 → ∃ s : Finset (Fin k), (∀ i ∈ s, k/2 ≤ i.val) ∧
        x = ∑ i : Fin k, if i ∈ s then (3 : ZMod m)^i.val else 0) ∧
      (∑ r ∈ univ.erase (0:ZMod m) with ¬ T^14 < m / Nat.gcd r.val m,
        ‖∑ x, (g x : ℂ) * stdAddChar (x*r)‖^2) ≤ 1/2

theorem main : H1 → H2 → OMA.R_mo_203696_R1_H1_R1.H1 := by
  rintro ⟨M,hM⟩ ⟨a,N,hN⟩
  refine ⟨a,15,max M N,?_⟩
  intro T ht
  obtain ⟨k,hk,hu,E,he,hE⟩ := hN T (by omega)
  obtain ⟨A,ha,hA⟩ := hM T (by omega) k hk
  refine ⟨A ∪ E,by have := card_union_le A E; omega,?_⟩
  intro m hm hmt hmc hn
  let : NeZero m := ⟨by omega⟩
  obtain ⟨f,hf,fo,fs,hi⟩ := hA m hmt hmc (fun e => hn (mem_union_left _ e))
  obtain ⟨g,hg,go,gs,lo⟩ := hE m hmt hmc (fun e => hn (mem_union_right _ e))
  refine Or.inr ⟨k,hu,combine T _ f g hf fo hg go ?_ hi lo⟩
  intro x y fx gy
  obtain ⟨s,hs,rfl⟩ := fs x fx
  obtain ⟨t,ht,rfl⟩ := gs y gy
  refine mem_image.mpr ⟨s ∪ t,mem_univ _,?_⟩
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s
  · have h' : i ∉ t := fun e => (Nat.not_lt_of_le (ht i e)) (hs i h)
    simp [h,h']
  · simp [h]
end OMA.R_mo_203696_R1_H1_R1_H1_R1
