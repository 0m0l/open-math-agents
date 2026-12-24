import OMAStatements.S_mo_443019
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_443019 Finsupp

variable {k : Type} [Field k]

lemma ind {W : Type} [AddCommGroup W] [Module k W] (f g : (ℕ →₀ k) →ₗ[k] W)
    (h : ∀ n c, f (single n c) = g (single n c)) (v : ℕ →₀ k) : f v = g v := by
  rw [Finsupp.lhom_ext h]

lemma vE0 (l c : k) : (vermaMod k l).E (single 0 c) = 0 := by
  simp [vermaMod]
lemma vE (l c : k) (n : ℕ) :
    (vermaMod k l).E (single (n+1) c) = single n (((n:k)+1) * (l - n) * c) := by
  simp [vermaMod]
lemma vF (l c : k) (n : ℕ) : (vermaMod k l).F (single n c) = single (n+1) c := by
  simp [vermaMod]
lemma vH (l c : k) (n : ℕ) : (vermaMod k l).H (single n c) = single n ((l - 2 * n) * c) := by
  simp [vermaMod]
lemma dE0 (l c : k) : (dualVermaMod k l).E (single 0 c) = 0 := by
  simp [dualVermaMod]
lemma dE (l c : k) (n : ℕ) : (dualVermaMod k l).E (single (n+1) c) = single n c := by
  simp [dualVermaMod]
lemma dF (l c : k) (n : ℕ) :
    (dualVermaMod k l).F (single n c) = single (n+1) (((n:k)+1) * (l - n) * c) := by
  simp [dualVermaMod]
lemma dH (l c : k) (n : ℕ) :
    (dualVermaMod k l).H (single n c) = single n ((l - 2 * n) * c) := by
  simp [dualVermaMod]

lemma vE_apply (l : k) (u : ℕ →₀ k) (n : ℕ) :
    ((vermaMod k l).E u) n = ((n:k)+1) * (l - n) * u (n+1) := by
  refine ind ((Finsupp.lapply n).comp (vermaMod k l).E)
    ((((n:k)+1) * (l - n)) • Finsupp.lapply (n+1)) ?_ u
  intro m c
  cases m with
  | zero => simp [vE0]
  | succ m =>
    by_cases h : m = n
    · subst h; simp [vE]
    · simp [vE, Finsupp.single_apply, h]

lemma dE_apply (l : k) (u : ℕ →₀ k) (n : ℕ) :
    ((dualVermaMod k l).E u) n = u (n+1) := by
  refine ind ((Finsupp.lapply n).comp (dualVermaMod k l).E) (Finsupp.lapply (n+1)) ?_ u
  intro m c
  cases m with
  | zero => simp [dE0]
  | succ m => simp [dE, Finsupp.single_apply]

lemma vF_apply (l : k) (u : ℕ →₀ k) (n : ℕ) : ((vermaMod k l).F u) (n+1) = u n := by
  refine ind ((Finsupp.lapply (n+1)).comp (vermaMod k l).F) (Finsupp.lapply n) ?_ u
  intro m c
  simp [vF, Finsupp.single_apply]

lemma vF_zero (l : k) (u : ℕ →₀ k) : ((vermaMod k l).F u) 0 = 0 := by
  refine ind ((Finsupp.lapply 0).comp (vermaMod k l).F) 0 ?_ u
  intro m c
  simp [vF]

lemma vH_apply (l : k) (u : ℕ →₀ k) (n : ℕ) :
    ((vermaMod k l).H u) n = (l - 2 * n) * u n := by
  refine ind ((Finsupp.lapply n).comp (vermaMod k l).H) ((l - 2 * (n:k)) • Finsupp.lapply n) ?_ u
  intro m c
  by_cases h : m = n
  · subst h; simp [vH]
  · simp [vH, Finsupp.single_apply, h]

lemma cas_v (l : k) (hl : l * (l + 2) = 0) : casimir (vermaMod k l) = 0 := by
  apply Finsupp.lhom_ext
  intro n c
  cases n with
  | zero =>
    simp only [casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, vE0, vH,
      map_zero, smul_zero, Finsupp.smul_single, ← Finsupp.single_add, LinearMap.zero_apply,
      zero_add, smul_eq_mul]
    rw [Finsupp.single_eq_zero]
    push_cast
    linear_combination c * hl
  | succ n =>
    simp only [casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, vE, vH, vF,
      Finsupp.smul_single, ← Finsupp.single_add, LinearMap.zero_apply, smul_eq_mul]
    rw [Finsupp.single_eq_zero]
    push_cast
    linear_combination c * hl

lemma cas_d (l : k) (hl : l * (l + 2) = 0) : casimir (dualVermaMod k l) = 0 := by
  apply Finsupp.lhom_ext
  intro n c
  cases n with
  | zero =>
    simp only [casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, dE0, dH,
      map_zero, smul_zero, Finsupp.smul_single, ← Finsupp.single_add, LinearMap.zero_apply,
      zero_add, smul_eq_mul]
    rw [Finsupp.single_eq_zero]
    push_cast
    linear_combination c * hl
  | succ n =>
    simp only [casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, dE, dH, dF,
      Finsupp.smul_single, ← Finsupp.single_add, LinearMap.zero_apply, smul_eq_mul]
    rw [Finsupp.single_eq_zero]
    push_cast
    linear_combination c * hl

/-- the pairing as a linear map in the first variable -/
noncomputable def wp (u : ℕ →₀ k) : (ℕ →₀ k) →ₗ[k] k :=
  Finsupp.lsum k fun n => (LinearMap.id : k →ₗ[k] k).smulRight (u n)

lemma wp_eq (φ u : ℕ →₀ k) : weightPair k φ u = wp u φ := by
  simp [weightPair, wp, Finsupp.sum]

lemma wp_single (u : ℕ →₀ k) (n : ℕ) (c : k) : wp u (single n c) = c * u n := by
  simp [wp]

lemma pair (φ u : ℕ →₀ k) :
    weightPair k ((dualVermaMod k 0).H φ) u = weightPair k φ ((vermaMod k 0).H u) ∧
    weightPair k ((dualVermaMod k 0).E φ) u = weightPair k φ ((vermaMod k 0).F u) ∧
    weightPair k ((dualVermaMod k 0).F φ) u = weightPair k φ ((vermaMod k 0).E u) := by
  simp only [wp_eq]
  refine ⟨ind ((wp u).comp (dualVermaMod k 0).H) (wp _) ?_ φ,
    ind ((wp u).comp (dualVermaMod k 0).E) (wp _) ?_ φ,
    ind ((wp u).comp (dualVermaMod k 0).F) (wp _) ?_ φ⟩
  · intro n c
    rw [LinearMap.comp_apply, dH, wp_single, wp_single, vH_apply]; ring
  · intro n c
    cases n with
    | zero => rw [LinearMap.comp_apply, dE0, wp_single, vF_zero]; simp
    | succ n => rw [LinearMap.comp_apply, dE, wp_single, wp_single, vF_apply]
  · intro n c
    rw [LinearMap.comp_apply, dF, wp_single, wp_single, vE_apply]; ring

lemma nondeg (φ : ℕ →₀ k) (h : ∀ u, weightPair k φ u = 0) : φ = 0 := by
  ext n
  have := h (single n 1)
  rw [wp_eq] at this
  have h2 := ind (wp (single n (1:k))) (Finsupp.lapply n) (by
    intro m c
    rw [wp_single]
    simp [Finsupp.single_apply, eq_comm]) φ
  rw [this] at h2
  simpa using h2.symm

section univ
variable {V : Type} [AddCommGroup V] [Module k V] (S : Sl2Mod k V) (w : V) (l : k)

lemma HF (v : V) : S.H (S.F v) = S.F (S.H v) - (2:k) • S.F v := by
  have := LinearMap.congr_fun S.bracket_HF v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [sub_eq_iff_eq_add] at this
  rw [this, neg_smul]; abel

lemma EF (v : V) : S.E (S.F v) = S.F (S.E v) + S.H v := by
  have := LinearMap.congr_fun S.bracket_EF v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
  rw [← this]; abel

lemma Hpow (h : S.H w = l • w) (n : ℕ) :
    S.H ((S.F ^ n) w) = (l - 2 * n) • (S.F ^ n) w := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, HF, ih, map_smul, ← sub_smul]
    congr 1; push_cast; ring

lemma Epow (h : S.H w = l • w) (h0 : S.E w = 0) (n : ℕ) :
    S.E ((S.F ^ (n+1)) w) = (((n:k)+1) * (l - n)) • (S.F ^ n) w := by
  induction n with
  | zero => simp [EF, h, h0]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, EF, ih, map_smul, Hpow S w l h,
      ← Module.End.mul_apply, ← pow_succ', ← add_smul]
    congr 1; push_cast; ring

noncomputable def um : (ℕ →₀ k) →ₗ[k] V :=
  Finsupp.lsum k fun n => (LinearMap.id : k →ₗ[k] k).smulRight ((S.F ^ n) w)

lemma um_single (n : ℕ) (c : k) : um S w (single n c) = c • (S.F ^ n) w := by
  simp [um]

lemma hom_ext {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {S : Sl2Mod k V} {T : Sl2Mod k W} (f g : Sl2Hom S T)
    (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; cases h; rfl

lemma univ (h : S.H w = l • w) (h0 : S.E w = 0) :
    ∃! f : Sl2Hom (vermaMod k l) S, f.toLinearMap (Finsupp.single 0 1) = w := by
  refine ⟨⟨um S w, ind ((um S w).comp (vermaMod k l).E) (S.E.comp (um S w)) ?_,
    ind ((um S w).comp (vermaMod k l).F) (S.F.comp (um S w)) ?_,
    ind ((um S w).comp (vermaMod k l).H) (S.H.comp (um S w)) ?_⟩, ?_, ?_⟩
  · intro n c
    cases n with
    | zero => simp [vE0, um_single, h0]
    | succ n =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, vE, um_single, um_single, map_smul,
        Epow S w l h h0, smul_smul]
      congr 1; ring
  · intro n c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, vF, um_single, um_single, map_smul,
      pow_succ', Module.End.mul_apply]
  · intro n c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, vH, um_single, um_single, map_smul,
      Hpow S w l h, smul_smul]
    congr 1; ring
  · simp [um_single]
  · intro g hg
    apply hom_ext
    apply Finsupp.lhom_ext
    intro n c
    change _ = um S w _
    have key : ∀ n : ℕ, g.toLinearMap (single n 1) = (S.F ^ n) w := by
      intro n
      induction n with
      | zero => simpa using hg
      | succ n ih => rw [← vF l, g.map_F, ih, pow_succ', Module.End.mul_apply]
    have hc : single n c = c • single n (1:k) := by simp
    rw [um_single, ← key, ← map_smul, ← hc]
end univ

lemma seq1 : ∃ (ι : Sl2Hom (vermaMod k (-2)) (vermaMod k 0))
       (π : Sl2Hom (vermaMod k 0) (trivialMod k)),
       Function.Injective ι.toLinearMap ∧
       Function.Surjective π.toLinearMap ∧
       LinearMap.range ι.toLinearMap = LinearMap.ker π.toLinearMap := by
  refine ⟨⟨(vermaMod k 0).F, ind ((vermaMod k 0).F.comp (vermaMod k (-2)).E)
      ((vermaMod k 0).E.comp (vermaMod k 0).F) ?_,
    ind ((vermaMod k 0).F.comp (vermaMod k (-2)).F)
      ((vermaMod k 0).F.comp (vermaMod k 0).F) ?_,
    ind ((vermaMod k 0).F.comp (vermaMod k (-2)).H)
      ((vermaMod k 0).H.comp (vermaMod k 0).F) ?_⟩,
    ⟨Finsupp.lapply 0, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n c
    cases n with
    | zero => simp [vE0, vF, vE]
    | succ n =>
      simp only [LinearMap.comp_apply, vE, vF]
      congr 1; push_cast; ring
  · intro n c
    simp only [LinearMap.comp_apply, vF]
  · intro n c
    simp only [LinearMap.comp_apply, vF, vH]
    congr 1; push_cast; ring
  · intro v; simp [vE_apply, trivialMod]
  · intro v; simp [vF_zero, trivialMod]
  · intro v; simp [vH_apply, trivialMod]
  · intro a b hab
    ext n
    have := DFunLike.congr_fun hab (n+1)
    simpa [vF_apply] using this
  · intro c
    exact ⟨single 0 c, by simp⟩
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Finsupp.lapply_apply]
    constructor
    · rintro ⟨u, rfl⟩; exact vF_zero _ _
    · intro hv
      refine ⟨(dualVermaMod k 0).E v, ?_⟩
      ext n
      cases n with
      | zero => rw [vF_zero, hv]
      | succ n => rw [vF_apply, dE_apply]

/-- normalising coefficients -/
noncomputable def d (k : Type) [Field k] : ℕ → k
  | 0 => 1
  | n+1 => d k n / (-(((n:k)+1+1) * ((n:k)+1)))

lemma c1 [CharZero k] (n : ℕ) : (n:k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
lemma c2 [CharZero k] (n : ℕ) : (n:k) + 1 + 1 ≠ 0 := by
  have := c1 (k := k) (n+1)
  push_cast at this; exact this

lemma d_ne [CharZero k] (n : ℕ) : d k n ≠ 0 := by
  induction n with
  | zero => simp [d]
  | succ n ih => exact div_ne_zero ih (neg_ne_zero.2 (mul_ne_zero (c2 n) (c1 n)))

lemma d_succ [CharZero k] (n : ℕ) : d k (n+1) * (-(((n:k)+1+1) * ((n:k)+1))) = d k n :=
  div_mul_cancel₀ _ (neg_ne_zero.2 (mul_ne_zero (c2 n) (c1 n)))

noncomputable def dg (k : Type) [Field k] : (ℕ →₀ k) →ₗ[k] (ℕ →₀ k) :=
  Finsupp.lsum k fun n => d k n • Finsupp.lsingle n

lemma dg_single (n : ℕ) (c : k) : dg k (single n c) = single n (d k n * c) := by
  simp [dg]

lemma dg_apply (u : ℕ →₀ k) (n : ℕ) : dg k u n = d k n * u n := by
  refine ind ((Finsupp.lapply n).comp (dg k)) (d k n • Finsupp.lapply n) ?_ u
  intro m c
  by_cases h : m = n
  · subst h; simp [dg_single]
  · simp [dg_single, Finsupp.single_apply, h]

lemma dg_surj [CharZero k] : Function.Surjective (dg k) := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, map_add _ _ _⟩
  | single n c =>
    refine ⟨single n ((d k n)⁻¹ * c), ?_⟩
    rw [dg_single, mul_inv_cancel_left₀ (d_ne n)]

lemma seq2 [CharZero k] : ∃ (j : Sl2Hom (trivialMod k) (dualVermaMod k 0))
       (q : Sl2Hom (dualVermaMod k 0) (vermaMod k (-2))),
       Function.Injective j.toLinearMap ∧
       Function.Surjective q.toLinearMap ∧
       LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
  refine ⟨⟨Finsupp.lsingle 0, ?_, ?_, ?_⟩,
    ⟨(dg k).comp (dualVermaMod k 0).E,
      ind (((dg k).comp (dualVermaMod k 0).E).comp (dualVermaMod k 0).E)
        ((vermaMod k (-2)).E.comp ((dg k).comp (dualVermaMod k 0).E)) ?_,
      ind (((dg k).comp (dualVermaMod k 0).E).comp (dualVermaMod k 0).F)
        ((vermaMod k (-2)).F.comp ((dg k).comp (dualVermaMod k 0).E)) ?_,
      ind (((dg k).comp (dualVermaMod k 0).E).comp (dualVermaMod k 0).H)
        ((vermaMod k (-2)).H.comp ((dg k).comp (dualVermaMod k 0).E)) ?_⟩, ?_, ?_, ?_⟩
  · intro v; simp [dE0, trivialMod]
  · intro v; simp [dF, trivialMod]
  · intro v; simp [dH, trivialMod]
  · intro n c
    rcases n with _ | _ | n
    · simp [dE0]
    · simp only [LinearMap.comp_apply, dE, dE0, dg_single, vE0, map_zero]
    · simp only [LinearMap.comp_apply, dE, dg_single, vE]
      congr 1
      rw [← d_succ n]; ring
  · intro n c
    rcases n with _ | n
    · simp [dE0, dF]
    · simp only [LinearMap.comp_apply, dE, dF, dg_single, vF]
      congr 1
      rw [← d_succ n]; push_cast; ring
  · intro n c
    rcases n with _ | n
    · simp [dE0, dH]
    · simp only [LinearMap.comp_apply, dE, dH, dg_single, vH]
      congr 1
      push_cast; ring
  · exact Finsupp.single_injective 0
  · intro v
    obtain ⟨u, rfl⟩ := dg_surj v
    refine ⟨(vermaMod k 0).F u, ?_⟩
    change dg k _ = _
    congr 1
    ext n
    rw [dE_apply, vF_apply]
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
      Finsupp.lsingle_apply]
    constructor
    · rintro ⟨u, rfl⟩; rw [dE0, map_zero]
    · intro hv
      refine ⟨v 0, ?_⟩
      ext n
      cases n with
      | zero => simp
      | succ n =>
        have := DFunLike.congr_fun hv n
        rw [dg_apply, dE_apply] at this
        have := (mul_eq_zero.1 this).resolve_left (d_ne n)
        simp [this]

lemma low [CharZero k] (U : Submodule k (ℕ →₀ k)) (hU : IsSl2Submodule (vermaMod k (-2)) U)
    (N : ℕ) : ∀ u ∈ U, u ≠ 0 → (∀ n, N < n → u n = 0) → single 0 (1:k) ∈ U := by
  induction N with
  | zero =>
    intro u hu h0 h
    have e : u = single 0 (u 0) := by
      ext n
      cases n with
      | zero => simp
      | succ n => simp [h (n+1) (Nat.succ_pos n)]
    have h1 : u 0 ≠ 0 := by
      intro h2; rw [h2, single_zero] at e; exact h0 e
    have h3 := U.smul_mem (u 0)⁻¹ hu
    rw [e] at h3
    simpa [h1] using h3
  | succ N ih =>
    intro u hu h0 h
    by_cases hN : u (N+1) = 0
    · refine ih u hu h0 fun n hn => ?_
      rcases Nat.lt_or_ge (N+1) n with h1 | h1
      · exact h n h1
      · rw [show n = N+1 by omega]; exact hN
    · refine ih _ (hU.1 u hu) ?_ fun n hn => ?_
      · intro h1
        have := DFunLike.congr_fun h1 N
        rw [vE_apply] at this
        have h4 : (-2 - (N:k)) ≠ 0 := by
          intro h5; apply c2 (k := k) N; linear_combination -h5
        exact mul_ne_zero (mul_ne_zero (c1 N) h4) hN this
      · rw [vE_apply, h (n+1) (by omega), mul_zero]

lemma irr [CharZero k] (U : Submodule k (ℕ →₀ k)) (hU : IsSl2Submodule (vermaMod k (-2)) U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hb : U = ⊥
  · exact Or.inl hb
  right
  obtain ⟨u, hu, h0⟩ := U.ne_bot_iff.1 hb
  have h1 : single 0 (1:k) ∈ U := low U hU (u.support.sup id) u hu h0 (by
    intro n hn
    by_contra h
    exact absurd (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)) (not_le.2 hn))
  have h2 : ∀ n, single n (1:k) ∈ U := by
    intro n
    induction n with
    | zero => exact h1
    | succ n ih => rw [← vF (-2)]; exact hU.2.1 _ ih
  rw [eq_top_iff]
  intro v _
  induction v using Finsupp.induction_linear with
  | zero => exact U.zero_mem
  | add f g hf hg => exact U.add_mem (hf trivial) (hg trivial)
  | single n c => simpa using U.smul_mem c (h2 n)

lemma noniso : ¬ ∃ e : Sl2Hom (vermaMod k 0) (dualVermaMod k 0),
    Function.Bijective e.toLinearMap := by
  rintro ⟨e, he, -⟩
  have h1 : (dualVermaMod k 0).E (e.toLinearMap (single 1 1)) = 0 := by
    rw [← e.map_E, show (1:ℕ) = 0 + 1 from rfl, vE]; simp
  have h2 : e.toLinearMap (single 1 1) = single 0 (e.toLinearMap (single 1 1) 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n => rw [← dE_apply 0, h1]; simp
  have h3 : e.toLinearMap (single 2 1) = 0 := by
    rw [show (2:ℕ) = 1 + 1 from rfl, ← vF 0, e.map_F, h2, dF]; simp
  have h4 := he (h3.trans (map_zero _).symm)
  simp at h4

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_443019.main := by
  intro k _ _
  exact ⟨⟨cas_v 0 (by ring), cas_d 0 (by ring), cas_v (-2) (by ring), pair, nondeg⟩,
    fun lam V _ _ S w h h0 => univ S w lam h h0, seq1, seq2, irr, noniso⟩
