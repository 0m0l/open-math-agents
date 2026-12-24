import OMAStatements.S_oeis_a192718

-- Credit: @drdedge
-- Agent: codex
-- Model: gpt-6

/-!
A Hankel matrix criterion for the density in A192718.

H1 gives full row rank for all initial blocks of d rows once N ≥ (d+2)².
H2 permits an adaptive choice of any growing number of these rows.
It asks for a generalised inverse B satisfying HBH = H with a bound on
the sum of squared entries. This condition ignores the kernel, so H1
is needed to turn it into a right inverse. Removing the constant row
direction and applying Young's inequality forces variance at least 1/4
in the limit. The 0-1 entries then give density 1/2 on the progression.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a192718.R1.lean
-- The progression indexing follows @tarnhold (PR #179872).
private lemma root_lift
    (h : ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma*g=1 →
      (∀ m : ℕ, PowerSeries.coeff (16*m+15) g = 0) ∧
      Filter.Tendsto (fun M : ℕ =>
        (Set.ncard {m : ℕ | m < M ∧ PowerSeries.coeff (16*m+7) g ≠ 0} : ℝ) / M)
        Filter.atTop (nhds (1/2))) : type_of% @OMA.S_oeis_a192718.main := by
  intro g hg
  obtain ⟨hz,ht⟩ := h g hg
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε he
  obtain ⟨N,hN⟩ := ht ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (2/ε)
  refine ⟨16*N+K+16, fun x hx => ?_⟩
  let M := (x+9)/16
  have hi : {k : ℕ | k ≤ x ∧ PowerSeries.coeff k g ≠ 0 ∧ k % 8 = 7} =
      (fun m : ℕ => 16*m+7) '' {m : ℕ | m < M ∧ PowerSeries.coeff (16*m+7) g ≠ 0} := by
    ext k
    simp only [Set.mem_image,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hle,hc,hr⟩
      have hk : 16*(k/16)+7 = k := by
        by_contra hn
        exact hc (by rw [← show 16*(k/16)+15=k by omega]; exact hz _)
      exact ⟨k/16,⟨by omega,by rwa [hk]⟩,hk⟩
    · rintro ⟨m,⟨hm,hc⟩,rfl⟩
      exact ⟨by omega,hc,by omega⟩
  have hm := hN M (by omega)
  have hp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hq : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hl : (x:ℝ) ≤ 16*M + 6 := by exact_mod_cast (show x ≤ 16*M + 6 by omega)
  have hu : 16*(M:ℝ) ≤ x + 9 := by exact_mod_cast (show 16*M ≤ x+9 by omega)
  have hw : 2*(M:ℝ) ≤ x := by exact_mod_cast (show 2*M ≤ x by omega)
  have he' := (div_lt_iff₀ he).mp (hK.trans_le (Nat.cast_le.mpr (show K ≤ x by omega)))
  rw [hi,Set.ncard_image_of_injective _ (by intro i j h; dsimp at h; omega)]
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ hp,div_lt_iff₀ hp] at hm
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ hq,div_lt_iff₀ hq]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hw he.le]


namespace A192718.Spectral

open Filter Finset

-- A left inverse on the row span becomes an exact right inverse.
private lemma row_dual {r d N : ℕ} (u : Fin r ↪ Fin d) (s : ℕ → ℝ) (B : Fin N → Fin r → ℝ)
    (hli : LinearIndependent ℝ (fun i : Fin r => fun j : Fin N => s ((u i).val+j.val)))
    (hB : ∀ i : Fin r, ∀ j : Fin N,
      (∑ k : Fin r, (∑ a : Fin N, s ((u i).val+a.val)*B a k)*s ((u k).val+j.val)) = s ((u i).val+j.val))
    (i k : Fin r) :
    (∑ a : Fin N, s ((u i).val+a.val)*B a k) = if i=k then 1 else 0 := by
  let f (t : Fin r) := (∑ a : Fin N, s ((u i).val+a.val)*B a t) - (if i=t then 1 else 0)
  have h : (∑ t : Fin r, f t • (fun j : Fin N => s ((u t).val+j.val))) = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, sub_mul, sum_sub_distrib,
      Pi.zero_apply, hB, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli f h k)

-- The projection away from constant rows has trace r-1.
private lemma dual_trace {r d N : ℕ} (u : Fin r ↪ Fin d) (hr : 0 < (r:ℝ)) (s : ℕ → ℝ) (B : Fin N → Fin r → ℝ)
    (h : ∀ i k : Fin r, (∑ a : Fin N, s ((u i).val+a.val)*B a k) = if i=k then 1 else 0) :
    (∑ i : Fin r, ∑ j : Fin N,
      (s ((u i).val+j.val) - (∑ k : Fin r, s ((u k).val+j.val))/r)*B j i) = (r:ℝ)-1 := by
  have ha (i : Fin r) :
      (∑ j : Fin N, ((∑ k : Fin r, s ((u k).val+j.val))/r)*B j i) = 1/(r:ℝ) := by
    simp_rw [div_mul_eq_mul_div, sum_mul, ← sum_div]
    rw [sum_comm]
    simp [h]
  simp only [sub_mul, sum_sub_distrib, ha, h, if_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

private lemma centred_le {r : ℕ} (hr : 0 < (r:ℝ)) (f : Fin r → ℝ) (p : ℝ) :
    (∑ i, (f i - (∑ k, f k)/r)^2) ≤ ∑ i, (f i-p)^2 := by
  let c := (∑ k, f k)/r
  have hz : ∑ i, (f i-c) = 0 := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,c]
    field_simp
    ring
  have he (i : Fin r) : (f i-p)^2 = (f i-c)^2 + 2*(c-p)*(f i-c) + (c-p)^2 := by ring
  simp_rw [he, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

private lemma row_square {N : ℕ} (s : ℕ → ℝ) (hs : ∀ n, s n = 0 ∨ s n = 1)
    (hN : 0 < (N:ℝ)) (p : ℝ) (hp : p=(∑ i ∈ range N, s i)/N) (i : ℕ) :
    (∑ j : Fin N, (s (i+j.val)-p)^2) ≤ N*(1/4-(p-1/2)^2) + i := by
  have hf : (∑ i ∈ range N, s i) = p*N := (eq_div_iff hN.ne').mp hp |>.symm
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact div_nonneg (sum_nonneg fun a _ => by rcases hs a with h | h <;> simp [h]) hN.le
  have hp1 : p ≤ 1 := by
    rw [hp,div_le_iff₀ hN,one_mul]
    simpa using sum_le_sum (s:=range N) (f:=s) (g:=fun _ => (1:ℝ))
      (fun a _ => by rcases hs a with h | h <;> simp [h])
  let f (k : ℕ) := (s k-p)^2
  have hs' (k : ℕ) : f k = (1-2*p)*s k + p^2 := by
    unfold f
    rcases hs k with h | h <;> rw [h] <;> ring
  have hsum : (∑ k ∈ range N, f k) = N*(1/4-(p-1/2)^2) := by
    simp_rw [hs', sum_add_distrib, ← mul_sum, hf, sum_const, nsmul_eq_mul,card_range]
    ring
  have hshift := sum_range_add f i N
  rw [add_comm i N, sum_range_add, hsum] at hshift
  have hu : (∑ k ∈ range i, f (N+k)) ≤ (i:ℝ) := by
    have hle (k : ℕ) : f k ≤ 1 := by
      unfold f
      rcases hs k with h | h <;> rw [h] <;> nlinarith
    simpa using sum_le_sum (s:=range i) (fun k _ => hle (N+k))
  have hlo : 0 ≤ ∑ k ∈ range i, f k := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (i+j)) N] at hshift
  change (∑ j : Fin N, f (i+j.val)) ≤ _
  linarith only [hu,hlo,hshift]


-- Young's inequality, summed over the two rectangular arrays.
private lemma dual_young {r N : ℕ} (X : Fin r → Fin N → ℝ) (B : Fin N → Fin r → ℝ) :
    8*(N:ℝ)*(∑ i, ∑ j, X i j*B j i) ≤
      16*(∑ i, ∑ j, (X i j)^2) + (N:ℝ)^2*(∑ i, ∑ j, (B j i)^2) := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    nlinarith only [sq_nonneg (4*X i j - N*B j i)]

private lemma dual_bound {r d N : ℕ} (u : Fin r ↪ Fin d) (hr : 0 < (r:ℝ)) (hN : 0 < (N:ℝ))
    (s : ℕ → ℝ) (hs : ∀ n, s n = 0 ∨ s n = 1)
    (hli : LinearIndependent ℝ (fun i : Fin r => fun j : Fin N => s ((u i).val+j.val)))
    (B : Fin N → Fin r → ℝ)
    (hB : ∀ i : Fin r, ∀ j : Fin N,
      (∑ k : Fin r, (∑ a : Fin N, s ((u i).val+a.val)*B a k)*s ((u k).val+j.val)) = s ((u i).val+j.val))
    (ε : ℝ) (hcost : (∑ i : Fin r, ∑ j : Fin N, (B j i)^2) ≤ (4+ε^2)*r/N)
    (p : ℝ) (hp : p=(∑ i ∈ range N, s i)/N) :
    16*(N:ℝ)*r*(p-1/2)^2 ≤ 8*(N:ℝ) + 16*(r:ℝ)*d + N*r*ε^2 := by
  let X (i : Fin r) (j : Fin N) := s ((u i).val+j.val) - (∑ k : Fin r, s ((u k).val+j.val))/r
  have htr : (∑ i, ∑ j, X i j*B j i) = (r:ℝ)-1 := dual_trace u hr s B (row_dual u s B hli hB)
  have hcen : (∑ i, ∑ j, (X i j)^2) ≤
      ∑ i : Fin r, ∑ j : Fin N, (s ((u i).val+j.val)-p)^2 := by
    rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun (i : Fin r) (j : Fin N) =>
      (s ((u i).val+j.val)-p)^2)]
    exact sum_le_sum fun j _ => centred_le hr (fun i : Fin r => s ((u i).val+j.val)) p
  have hcen' : (∑ i, ∑ j, (X i j)^2) ≤ r*(N*(1/4-(p-1/2)^2) + d) := by
    refine hcen.trans ?_
    have hrow (i : Fin r) : (∑ j : Fin N, (s ((u i).val+j.val)-p)^2) ≤ N*(1/4-(p-1/2)^2) + d :=
      (row_square s hs hN p hp (u i).val).trans (add_le_add le_rfl (Nat.cast_le.mpr (u i).isLt.le))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => hrow i)
  have h := dual_young X B
  rw [htr] at h
  have hcost' := mul_le_mul_of_nonneg_right ((le_div_iff₀ hN).mp hcost) hN.le
  nlinarith only [h,hcen',hcost']

/-- A low-energy generalised inverse of the binary Hankel matrix forces parity balance.
The row rank is an essential independent arithmetic input. -/
private theorem spectral_limit (s : ℕ → ℝ) (hs : ∀ n, s n = 0 ∨ s n = 1)
    (h1 : ∀ᶠ r : ℕ in atTop, ∀ N : ℕ, (r+2)^2 ≤ N →
      LinearIndependent ℝ (fun i : Fin r => fun j : Fin N => s (i.val+j.val)))
    (h2 : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∀ᶠ N : ℕ in atTop,
      ∃ r d : ℕ, R ≤ r ∧ (d+2)^2 ≤ N ∧ ∃ u : Fin r ↪ Fin d, ∃ B : Fin N → Fin r → ℝ,
        (∀ i : Fin r, ∀ j : Fin N,
          (∑ k : Fin r, (∑ a : Fin N, s ((u i).val+a.val)*B a k)*s ((u k).val+j.val)) = s ((u i).val+j.val)) ∧
        (∑ i : Fin r, ∑ j : Fin N, (B j i)^2) ≤ (4+ε)*r/N) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, s i)/(N:ℝ)) atTop (nhds (1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨R,hR⟩ := eventually_atTop.mp h1
  obtain ⟨L,hL⟩ := exists_nat_gt (2/ε^2)
  filter_upwards [eventually_gt_atTop 0,h2 (ε^2) (by positivity) (max R L)] with N hN h
  obtain ⟨r,d,hrr,hdN,u,B,hB,hcost⟩ := h
  have hrd : r ≤ d := by simpa using Fintype.card_le_of_injective _ u.injective
  have hRr : R ≤ r := (max_le_iff.mp hrr).1
  have hl : 2/ε^2 < (r:ℝ) := hL.trans_le (Nat.cast_le.mpr (max_le_iff.mp hrr).2)
  have hr' : 0 < (r:ℝ) := lt_trans (by positivity) hl
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN

  have hsmall : (r:ℝ)*d ≤ N := by
    have h : r*d ≤ N := by nlinarith
    exact_mod_cast h
  let p := (∑ i ∈ range N, s i)/(N:ℝ)
  have hbound := dual_bound u hr' hN' s hs ((hR d (hRr.trans hrd) N hdN).comp u u.injective) B hB ε hcost p rfl
  have hlarge := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp hl) hN'
  have hsq : (p-1/2)^2 < ε^2 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 16*(N:ℝ)*r)
    nlinarith only [hbound,hlarge,hsmall,hN']
  rw [Real.dist_eq]
  change |p-1/2| < ε
  exact (sq_lt_sq₀ (abs_nonneg _) he.le).mp (by rwa [sq_abs])

end A192718.Spectral

namespace OMA.R_oeis_a192718_R3
open Finset PowerSeries Filter

def H1 : Prop :=
  ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma*g=1 →
    (∀ m : ℕ, coeff (16*m+15) g = 0) ∧
    (let s := fun i : ℕ => ((coeff (16*i+7) g).val : ℝ)
     ∀ r N : ℕ, (r+2)^2 ≤ N →
       LinearIndependent ℝ (fun i : Fin r => fun j : Fin N => s (i.val+j.val)))

def H2 : Prop :=
  ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma*g=1 →
    let s := fun i : ℕ => ((coeff (16*i+7) g).val : ℝ)
    ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∀ᶠ N : ℕ in atTop,
      ∃ r d : ℕ, R ≤ r ∧ (d+2)^2 ≤ N ∧ ∃ u : Fin r ↪ Fin d, ∃ B : Fin N → Fin r → ℝ,
        (∀ i : Fin r, ∀ j : Fin N,
          (∑ k : Fin r, (∑ a : Fin N, s ((u i).val+a.val)*B a k)*s ((u k).val+j.val)) = s ((u i).val+j.val)) ∧
        (∑ i : Fin r, ∑ j : Fin N, (B j i)^2) ≤ (4+ε)*r/N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192718.main := by
  intro h1 h2
  apply root_lift
  intro g hg
  obtain ⟨h15,hr⟩ := h1 g hg
  refine ⟨h15,?_⟩
  let s := fun i : ℕ => ((coeff (16*i+7) g).val : ℝ)
  have hb : ∀ x : ZMod 2, (x.val:ℝ) = if x ≠ 0 then 1 else 0 := by
    intro x
    rcases (show ∀ y : ZMod 2, y=0 ∨ y=1 by decide) x with rfl | rfl
    · simp
    · rw [if_pos one_ne_zero,show (1:ZMod 2).val=1 by decide,Nat.cast_one]
  have hs (n : ℕ) : s n=0 ∨ s n=1 := by unfold s; rw [hb]; split <;> simp
  have hcount (M : ℕ) : (Set.ncard {m : ℕ | m < M ∧ coeff (16*m+7) g ≠ 0} : ℝ) =
      ∑ i ∈ range M, s i := by
    have he : {m : ℕ | m < M ∧ coeff (16*m+7) g ≠ 0} =
        (↑((range M).filter (fun m => coeff (16*m+7) g ≠ 0)) : Set ℕ) := by
      ext i
      simp
    rw [he,Set.ncard_coe_finset]
    simp only [s,hb,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hcount]
  exact A192718.Spectral.spectral_limit s hs (Eventually.of_forall hr) (h2 g hg)
end OMA.R_oeis_a192718_R3
