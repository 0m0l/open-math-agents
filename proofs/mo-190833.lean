import OMAStatements.S_mo_190833

/-!
# Proof of OMA.S_mo_190833.main

We construct the explicit `ℚ`-linear equivalence between `(G →₀ T M N) ⧸ LS H a b` and
`T M N ⧸ RS H a b`.

In the forward direction, `Finsupp.lsum ℚ fun g => (RS H a b).mkQ.comp (diag a b g)` maps
`Finsupp.single g t` to `mkQ (diag a b g t)`. Both generators of `LS H a b` lie in its
kernel: `inner` produces `diag a b h.val (diag a b g t) - diag a b g t ∈ RS H a b`, and
`outer` vanishes by multiplicativity of `diag a b`.

In the backward direction, `t ↦ (LS H a b).mkQ (Finsupp.single 1 t)` annihilates every
generator `diag a b h.val t - t` of `RS H a b`, because inside `(G →₀ T M N) ⧸ LS H a b`
we have `[1, diag a b h t] = [1 * h, t] = [h * 1, t] = [1, t]` via `outer` and `inner`.
Both composites equal the identity on generators `Finsupp.single g t` and `t`.
-/

namespace MO190833Proof

open OMA.S_mo_190833

universe u v w

private lemma diag_one {G : Type u} {M : Type v} {N : Type w}
    [Group G] [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (a : Representation ℚ G M) (b : Representation ℚ G N) :
    diag a b 1 = LinearMap.id := by
  dsimp [diag]
  rw [map_one, map_one]
  exact TensorProduct.map_id

private lemma diag_mul {G : Type u} {M : Type v} {N : Type w}
    [Group G] [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (a : Representation ℚ G M) (b : Representation ℚ G N) (g k : G) :
    diag a b (g * k) = (diag a b g).comp (diag a b k) := by
  dsimp [diag]
  rw [map_mul, map_mul]
  exact TensorProduct.map_comp _ _ _ _

private lemma single_diag_sub_single_mem {G : Type u} {M : Type v} {N : Type w}
    [Group G] [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N)
    (g k : G) (t : T M N) :
    Finsupp.single g (diag a b k t) - Finsupp.single (g * k) t ∈ LS H a b := by
  have hmem : Finsupp.single (g * k) t - Finsupp.single g (diag a b k t) ∈ LS H a b :=
    Submodule.subset_span (LRel.outer g k t)
  simpa using (LS H a b).neg_mem hmem

theorem proof_main :
    ∀ {G : Type u} {M : Type v} {N : Type w} [Group G] [AddCommGroup M] [Module ℚ M]
      [AddCommGroup N] [Module ℚ N]
      (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N),
      ∃ e : ((G →₀ T M N) ⧸ LS H a b) ≃ₗ[ℚ] (T M N ⧸ RS H a b),
        ∀ g t, e ((LS H a b).mkQ (Finsupp.single g t)) = (RS H a b).mkQ (diag a b g t) := by
  intro G M N _ _ _ _ _ H a b
  let fwdRaw : (G →₀ T M N) →ₗ[ℚ] (T M N ⧸ RS H a b) :=
    Finsupp.lsum ℚ fun g => (RS H a b).mkQ.comp (diag a b g)
  have hfwd_ker : LS H a b ≤ LinearMap.ker fwdRaw := by
    rw [LS]
    refine Submodule.span_le.mpr fun x hx => ?_
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hx with ⟨h, g, t⟩ | ⟨g, k, t⟩
    · simp only [fwdRaw, map_sub, Finsupp.lsum_single, LinearMap.comp_apply, diag_mul]
      rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨h, diag a b g t, rfl⟩
    · simp only [fwdRaw, map_sub, Finsupp.lsum_single, LinearMap.comp_apply,
        diag_mul, sub_self]
  let fwd : ((G →₀ T M N) ⧸ LS H a b) →ₗ[ℚ] (T M N ⧸ RS H a b) :=
    Submodule.liftQ (LS H a b) fwdRaw hfwd_ker
  let bwdRaw : T M N →ₗ[ℚ] ((G →₀ T M N) ⧸ LS H a b) :=
    (LS H a b).mkQ.comp (Finsupp.lsingle 1)
  have hbwd_ker : RS H a b ≤ LinearMap.ker bwdRaw := by
    rw [RS]
    refine Submodule.span_le.mpr fun x hx => ?_
    rcases hx with ⟨h, t, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    dsimp [bwdRaw]
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    have h1 : Finsupp.single 1 (diag a b h.val t) - Finsupp.single (1 * h.val) t ∈ LS H a b :=
      single_diag_sub_single_mem H a b 1 h.val t
    have h2 : Finsupp.single (h.val * 1) t - Finsupp.single 1 t ∈ LS H a b :=
      Submodule.subset_span (LRel.inner h 1 t)
    rw [one_mul] at h1
    rw [mul_one] at h2
    have hadd := (LS H a b).add_mem h1 h2
    simpa [sub_add_sub_cancel] using hadd
  let bwd : (T M N ⧸ RS H a b) →ₗ[ℚ] ((G →₀ T M N) ⧸ LS H a b) :=
    Submodule.liftQ (RS H a b) bwdRaw hbwd_ker
  have hfb : fwd.comp bwd = LinearMap.id := by
    refine LinearMap.ext ((Submodule.mkQ_surjective (RS H a b)).forall.mpr fun t => ?_)
    simp [fwd, bwd, fwdRaw, bwdRaw, diag_one]
  have hbf : bwd.comp fwd = LinearMap.id := by
    refine LinearMap.ext ((Submodule.mkQ_surjective (LS H a b)).forall.mpr fun x => ?_)
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx hy ⊢
      rw [hx, hy]
    | single g t =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, Submodule.mkQ_apply,
        Submodule.liftQ_apply, fwdRaw, bwdRaw, Finsupp.lsum_single, Finsupp.lsingle_apply]
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      have hmem := single_diag_sub_single_mem H a b 1 g t
      rwa [one_mul] at hmem
  refine ⟨LinearEquiv.ofLinearMap fwd bwd hfb hbf, fun g t => ?_⟩
  simp [fwd, fwdRaw]

end MO190833Proof

theorem OMA.solution : type_of% @OMA.S_mo_190833.main := MO190833Proof.proof_main
