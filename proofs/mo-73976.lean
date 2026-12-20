import OMAStatements.S_mo_73976

open OMA.S_mo_73976
open scoped InnerProductSpace

namespace OMA.P_mo_73976

private lemma list_prod_inv_reverse {G : Type*} [Group G] (l : List G) :
    l.prod⁻¹ = (l.reverse.map (·⁻¹)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, mul_inv_rev, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, List.prod_append, List.prod_nil, mul_one, ih]

private lemma list_ofFn_rev_map {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i : Fin n => f i.rev) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.rev]
    omega

private lemma list_ofFn_eq_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn f = (List.finRange n).map f := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

noncomputable def shiftEquiv (P : ℕ) [NeZero P] (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    PiLp 2 (fun _ : Fin P => W) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin P => W) where
  toFun x := WithLp.toLp 2 (fun t : Fin P => x (t + 1))
  invFun x := WithLp.toLp 2 (fun t : Fin P => x (t - 1))
  map_add' _ _ := by ext t; rfl
  map_smul' _ _ := by ext t; rfl
  left_inv x := by ext t; simp [sub_add_cancel]
  right_inv x := by ext t; simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_equiv (Equiv.addRight (1 : Fin P)) _ _ (fun _ => rfl)

noncomputable def diagEquivHom {P : ℕ} (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    (Fin P → (W ≃ₗᵢ[ℂ] W)) →*
      (PiLp 2 (fun _ : Fin P => W) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin P => W)) where
  toFun f :=
    { toFun := fun x => WithLp.toLp 2 (fun t => f t (x t))
      invFun := fun x => WithLp.toLp 2 (fun t => (f t).symm (x t))
      map_add' := fun _ _ => by ext t; simp
      map_smul' := fun _ _ => by ext t; simp
      left_inv := fun _ => by ext t; simp
      right_inv := fun _ => by ext t; simp
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        simp }
  map_one' := by ext x t; rfl
  map_mul' _ _ := by ext x t; rfl

private lemma shift_mul_diag {P : ℕ} [NeZero P] (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (f : Fin P → (W ≃ₗᵢ[ℂ] W)) :
    shiftEquiv P W * diagEquivHom W f =
      diagEquivHom W (fun t => f (t + 1)) * shiftEquiv P W := by
  ext x t
  rfl

private lemma extend_unitary_on {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (T : H ≃ₗᵢ[ℂ] H) (S : Submodule ℂ H) (_hSW : S ≤ W)
    (hTW : ∀ x ∈ S, T x ∈ W) :
    ∃ V : ↥W ≃ₗᵢ[ℂ] ↥W,
      ∀ x (hxS : x ∈ S) (hxW : x ∈ W), V ⟨x, hxW⟩ = ⟨T x, hTW x hxS⟩ := by
  let S' : Submodule ℂ ↥W := S.comap W.subtype
  let L : ↥S' →ₗᵢ[ℂ] ↥W :=
    { toFun := fun v => ⟨T v.1.1, hTW v.1.1 v.2⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp
      norm_map' := fun x => by simp [T.norm_map] }
  let Lext : ↥W →ₗᵢ[ℂ] ↥W := L.extend
  have hsurj : Function.Surjective Lext :=
    LinearMap.surjective_of_injective (f := Lext.toLinearMap) Lext.injective
  refine ⟨LinearIsometryEquiv.ofSurjective Lext hsurj, ?_⟩
  intro x hxS hxW
  have hxS' : (⟨x, hxW⟩ : ↥W) ∈ S' := hxS
  ext
  exact congr_arg Subtype.val (L.extend_apply ⟨⟨x, hxW⟩, hxS'⟩)

private noncomputable def blockSub {k : ℕ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : Gen k → U H) : ℕ → Submodule ℂ H → Submodule ℂ H
  | 0, S => S
  | m + 1, S =>
      blockSub r m S ⊔
        ⨆ (g : Gen k) (dir : Bool),
          (blockSub r m S).map (cond dir (r g) (r g)⁻¹).toLinearMap

private lemma blockSub_mono {k : ℕ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : Gen k → U H) {m n : ℕ} (h : m ≤ n) (S : Submodule ℂ H) :
    blockSub r m S ≤ blockSub r n S := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans le_sup_left

private lemma blockSub_finiteDimensional {k : ℕ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : Gen k → U H) (m : ℕ) (S : Submodule ℂ H) [FiniteDimensional ℂ S] :
    FiniteDimensional ℂ (blockSub r m S) := by
  induction m with
  | zero => assumption
  | succ m ih =>
    simp only [blockSub]
    have : FiniteDimensional ℂ (blockSub r m S) := ih
    apply Submodule.finiteDimensional_sup

private lemma blockSub_step_mem {k : ℕ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : Gen k → U H) (m : ℕ) (S : Submodule ℂ H)
    {x : H} (hx : x ∈ blockSub r m S) (g : Gen k) (dir : Bool) :
    cond dir (r g) (r g)⁻¹ x ∈ blockSub r (m + 1) S := by
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_iSup_of_mem g ?_
  refine Submodule.mem_iSup_of_mem dir ?_
  exact ⟨x, hx, rfl⟩

private lemma lift_mk_mem_blockSub {k : ℕ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : Gen k → U H) (S : Submodule ℂ H)
    (L : List (Gen k × Bool)) {y : H} (hy : y ∈ S) :
    FreeGroup.lift r (FreeGroup.mk L) y ∈ blockSub r L.length S := by
  induction L with
  | nil => simpa [blockSub] using hy
  | cons hd tl ih =>
    rw [FreeGroup.lift_mk, List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    exact blockSub_step_mem r tl.length S ih hd.1 hd.2

private def rSlice {k : ℕ} {G : Type*} [Group G] (C D : Fin k → G) : G :=
  (List.ofFn (fun i : Fin k => C i * D i * (C i)⁻¹ * (D i)⁻¹)).prod

private lemma rSlice_swap_rev {k : ℕ} {G : Type*} [Group G] (C D : Fin k → G) :
    rSlice (fun i => D i.rev) (fun i => C i.rev) = (rSlice C D)⁻¹ := by
  unfold rSlice
  rw [list_prod_inv_reverse, list_ofFn_rev_map]
  simp only [List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply]
  group

private lemma rSlice_inv_eq_rev_map {k : ℕ} {G : Type*} [Group G] (C D : Fin k → G) :
    (rSlice C D)⁻¹ =
      ((List.finRange k).reverse.map (fun i => D i * C i * (D i)⁻¹ * (C i)⁻¹)).prod := by
  unfold rSlice
  rw [list_prod_inv_reverse, list_ofFn_eq_map_finRange, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  group

private noncomputable def bNat {G : Type*} [Group G]
    (R_s : ℕ → G) (B0 : G) : ℕ → G
  | 0 => B0
  | n + 1 => (R_s n)⁻¹ * bNat R_s B0 n

private lemma bNat_zero {G : Type*} [Group G] (R_s : ℕ → G) (B0 : G) :
    bNat R_s B0 0 = B0 := rfl

private lemma bNat_succ {G : Type*} [Group G] (R_s : ℕ → G) (B0 : G) (n : ℕ) :
    bNat R_s B0 (n + 1) = (R_s n)⁻¹ * bNat R_s B0 n := rfl

private lemma bNat_symm {G : Type*} [Group G]
    (M : ℕ) (R_s : ℕ → G) (B0 : G)
    (hsymm : ∀ j ≤ M, R_s (M + 1 + j) = (R_s (M - j))⁻¹) :
    ∀ j ≤ M + 1, bNat R_s B0 (M + 1 + j) = bNat R_s B0 (M + 1 - j) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hjM : j ≤ M := Nat.le_of_succ_le_succ hj
    have ih' := ih (Nat.le_succ_of_le hjM)
    have h1 : M + 1 + (j + 1) = (M + 1 + j) + 1 := by omega
    have h2 : M + 1 - j = (M - j) + 1 := by omega
    have h3 : M + 1 - (j + 1) = M - j := by omega
    rw [h1, bNat, ih', h2, bNat, hsymm j hjM, inv_inv, h3, ← mul_assoc, mul_inv_cancel, one_mul]

private lemma inv_agree_of_fwd {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : Submodule ℂ H) (U_W : U ↥W) (T : U H) (S : Submodule ℂ H)
    (hagree : ∀ v ∈ S, ∀ (hvW : v ∈ W) (hTvW : T v ∈ W), U_W ⟨v, hvW⟩ = ⟨T v, hTvW⟩)
    {x : H} (hxW : x ∈ W) (hTinvS : T⁻¹ x ∈ S) (hTinvW : T⁻¹ x ∈ W) :
    U_W⁻¹ ⟨x, hxW⟩ = ⟨T⁻¹ x, hTinvW⟩ := by
  have hfwd := hagree (T⁻¹ x) hTinvS hTinvW (by simpa using hxW)
  have h1 : U_W ⟨T⁻¹ x, hTinvW⟩ = ⟨x, hxW⟩ := by
    rw [hfwd]
    ext
    simp
  rw [← h1]
  exact LinearIsometryEquiv.symm_apply_apply U_W _

private lemma rSlice_prod_mem_blockSub {k : ℕ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : Gen k → U H) (S : Submodule ℂ H) (l : List (Fin k)) (m : ℕ)
    {u : H} (hu : u ∈ blockSub r m S) :
    ((l.map (fun i => r (.inr (i, true)) * r (.inr (i, false)) *
      (r (.inr (i, true)))⁻¹ * (r (.inr (i, false)))⁻¹)).prod u) ∈
      blockSub r (m + 4 * l.length) S := by
  induction l generalizing m u with
  | nil => simpa using hu
  | cons j tl ih =>
    simp only [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      List.length_cons]
    have htl := ih m hu
    have h1 := blockSub_step_mem r (m + 4 * tl.length) S htl (.inr (j, false)) false
    have h2 := blockSub_step_mem r (m + 4 * tl.length + 1) S h1 (.inr (j, true)) false
    have h3 := blockSub_step_mem r (m + 4 * tl.length + 2) S h2 (.inr (j, false)) true
    have h4 := blockSub_step_mem r (m + 4 * tl.length + 3) S h3 (.inr (j, true)) true
    have heq : m + 4 * (tl.length + 1) = m + 4 * tl.length + 1 + 1 + 1 + 1 := by omega
    rw [heq]
    exact h4

private lemma rSlice_inv_agree {k : ℕ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : Gen k → U H) (BigBase W : Submodule ℂ H)
    (s : ℕ)
    (C_s D_s : Fin k → U ↥W)
    (hW : ∀ m ≤ 4 * k + 5,
      (blockSub r m BigBase).map (((r (.inl false)) ^ s : U H).toLinearMap) ≤ W)
    (hC : ∀ i v, v ∈ (blockSub r (4 * k + 4) BigBase).map (((r (.inl false)) ^ s : U H).toLinearMap) →
      ∀ (hvW : v ∈ W) (hTvW : ((r (.inl false)) ^ s * r (.inr (i, false)) * ((r (.inl false)) ^ s)⁻¹) v ∈ W),
      C_s i ⟨v, hvW⟩ = ⟨((r (.inl false)) ^ s * r (.inr (i, false)) * ((r (.inl false)) ^ s)⁻¹) v, hTvW⟩)
    (hD : ∀ i v, v ∈ (blockSub r (4 * k + 4) BigBase).map (((r (.inl false)) ^ s : U H).toLinearMap) →
      ∀ (hvW : v ∈ W) (hTvW : ((r (.inl false)) ^ s * r (.inr (i, true)) * ((r (.inl false)) ^ s)⁻¹) v ∈ W),
      D_s i ⟨v, hvW⟩ = ⟨((r (.inl false)) ^ s * r (.inr (i, true)) * ((r (.inl false)) ^ s)⁻¹) v, hTvW⟩)
    (l : List (Fin k))
    (m : ℕ) (hm : m + 4 * l.length ≤ 4 * k + 4)
    (u : H) (hu : u ∈ blockSub r m BigBase)
    (huW : ((r (.inl false)) ^ s) u ∈ W)
    (hresW : ((r (.inl false)) ^ s)
      ((l.map (fun i => r (.inr (i, true)) * r (.inr (i, false)) *
        (r (.inr (i, true)))⁻¹ * (r (.inr (i, false)))⁻¹)).prod u) ∈ W) :
    ((l.map (fun i => D_s i * C_s i * (D_s i)⁻¹ * (C_s i)⁻¹)).prod)
      ⟨((r (.inl false)) ^ s) u, huW⟩ =
      ⟨((r (.inl false)) ^ s)
        ((l.map (fun i => r (.inr (i, true)) * r (.inr (i, false)) *
          (r (.inr (i, true)))⁻¹ * (r (.inr (i, false)))⁻¹)).prod u), hresW⟩ := by
  induction l generalizing m u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, LinearIsometryEquiv.coe_one, id_eq]
  | cons i tl ih =>
    simp only [List.length_cons] at hm
    simp only [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    let a_s : U H := (r (.inl false)) ^ s
    let prod_r := (tl.map (fun i => r (.inr (i, true)) * r (.inr (i, false)) *
      (r (.inr (i, true)))⁻¹ * (r (.inr (i, false)))⁻¹)).prod
    have hu_tl : prod_r u ∈ blockSub r (m + 4 * tl.length) BigBase :=
      rSlice_prod_mem_blockSub r BigBase tl m hu
    have hu_tl_W : a_s (prod_r u) ∈ W :=
      hW (m + 4 * tl.length) (by omega) ⟨prod_r u, hu_tl, rfl⟩
    rw [ih m (by omega) u hu huW hu_tl_W]
    let u0 := prod_r u
    have hu0 : u0 ∈ blockSub r (m + 4 * tl.length) BigBase := hu_tl
    let u1 := (r (.inr (i, false)))⁻¹ u0
    have hu1 : u1 ∈ blockSub r (m + 4 * tl.length + 1) BigBase :=
      blockSub_step_mem r _ BigBase hu0 (.inr (i, false)) false
    let u2 := (r (.inr (i, true)))⁻¹ u1
    have hu2 : u2 ∈ blockSub r (m + 4 * tl.length + 2) BigBase :=
      blockSub_step_mem r _ BigBase hu1 (.inr (i, true)) false
    let u3 := r (.inr (i, false)) u2
    have hu3 : u3 ∈ blockSub r (m + 4 * tl.length + 3) BigBase :=
      blockSub_step_mem r _ BigBase hu2 (.inr (i, false)) true
    have hu1W : a_s u1 ∈ W := hW (m + 4 * tl.length + 1) (by omega) ⟨u1, hu1, rfl⟩
    have hu2W : a_s u2 ∈ W := hW (m + 4 * tl.length + 2) (by omega) ⟨u2, hu2, rfl⟩
    have hu3W : a_s u3 ∈ W := hW (m + 4 * tl.length + 3) (by omega) ⟨u3, hu3, rfl⟩
    have hu1S : a_s u1 ∈ (blockSub r (4 * k + 4) BigBase).map a_s.toLinearMap :=
      ⟨u1, blockSub_mono r (by omega) BigBase hu1, rfl⟩
    have hu2S : a_s u2 ∈ (blockSub r (4 * k + 4) BigBase).map a_s.toLinearMap :=
      ⟨u2, blockSub_mono r (by omega) BigBase hu2, rfl⟩
    have hu3S : a_s u3 ∈ (blockSub r (4 * k + 4) BigBase).map a_s.toLinearMap :=
      ⟨u3, blockSub_mono r (by omega) BigBase hu3, rfl⟩
    have hstep1 : (C_s i)⁻¹ ⟨a_s u0, hu_tl_W⟩ = ⟨a_s u1, hu1W⟩ := by
      have h1 := inv_agree_of_fwd W (C_s i) (a_s * r (.inr (i, false)) * a_s⁻¹)
        ((blockSub r (4 * k + 4) BigBase).map a_s.toLinearMap) (hC i) hu_tl_W
        (by
          have hinv : (a_s * r (.inr (i, false)) * a_s⁻¹)⁻¹ (a_s u0) = a_s u1 := by
            simp [a_s, u1, mul_assoc]
          rw [hinv]
          exact hu1S)
        (by
          have hinv : (a_s * r (.inr (i, false)) * a_s⁻¹)⁻¹ (a_s u0) = a_s u1 := by
            simp [a_s, u1, mul_assoc]
          rw [hinv]
          exact hu1W)
      rw [h1]
      ext
      simp [a_s, u1, u0, mul_assoc]
    have hstep2 : (D_s i)⁻¹ ⟨a_s u1, hu1W⟩ = ⟨a_s u2, hu2W⟩ := by
      have h2 := inv_agree_of_fwd W (D_s i) (a_s * r (.inr (i, true)) * a_s⁻¹)
        ((blockSub r (4 * k + 4) BigBase).map a_s.toLinearMap) (hD i) hu1W
        (by
          have hinv : (a_s * r (.inr (i, true)) * a_s⁻¹)⁻¹ (a_s u1) = a_s u2 := by
            simp [a_s, u2, mul_assoc]
          rw [hinv]
          exact hu2S)
        (by
          have hinv : (a_s * r (.inr (i, true)) * a_s⁻¹)⁻¹ (a_s u1) = a_s u2 := by
            simp [a_s, u2, mul_assoc]
          rw [hinv]
          exact hu2W)
      rw [h2]
      ext
      simp [a_s, u2, mul_assoc]
    have hstep3 : C_s i ⟨a_s u2, hu2W⟩ = ⟨a_s u3, hu3W⟩ := by
      have heq : (a_s * r (.inr (i, false)) * a_s⁻¹) (a_s u2) = a_s u3 := by
        simp [a_s, u3, mul_assoc]
      have h3' := hC i (a_s u2) hu2S hu2W (by rw [heq]; exact hu3W)
      rw [h3']
      ext
      simp [a_s, u3]
    have hstep4 : D_s i ⟨a_s u3, hu3W⟩ =
        ⟨a_s (r (.inr (i, true)) u3), by simpa [a_s, prod_r, u0, u1, u2, u3, mul_assoc] using hresW⟩ := by
      have heq : (a_s * r (.inr (i, true)) * a_s⁻¹) (a_s u3) = a_s (r (.inr (i, true)) u3) := by
        simp [a_s, mul_assoc]
      have h4' := hD i (a_s u3) hu3S hu3W (by
        rw [heq]
        simpa [a_s, prod_r, u0, u1, u2, u3, mul_assoc] using hresW)
      rw [h4']
      ext
      simp [a_s]
    rw [hstep1, hstep2, hstep3, hstep4]

end OMA.P_mo_73976

theorem OMA.solution : type_of% @OMA.S_mo_73976.main := by
  intro k H _ _ r hsurf s hs F ε hε
  classical
  let L : ℕ := F.sup (fun w => w.out.length)
  let δ : ℝ := min ε 1
  have hδpos : 0 < δ := lt_min hε zero_lt_one
  have hδle1 : δ ≤ 1 := min_le_right ε 1
  have hδleε : δ ≤ ε := min_le_left ε 1
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((8 * (L : ℝ) + 8) / δ ^ 2)
  have hN_gt_2L : 2 * L < N := by
    have h1 : (2 * L : ℝ) ≤ (8 * (L : ℝ) + 8) / δ ^ 2 := by
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast h1.trans_lt hN_gt
  have hN_pos : 0 < N := by omega
  let M : ℕ := N + 2 * L
  let P : ℕ := 2 * M + 2
  have : NeZero P := ⟨by omega⟩
  let a : U H := r (.inl false)
  let b : U H := r (.inl true)
  let S_words := OMA.P_mo_73976.blockSub r (L + 1) (Submodule.span ℂ (s : Set H))
  have : FiniteDimensional ℂ (Submodule.span ℂ (s : Set H)) :=
    FiniteDimensional.span_of_finite ℂ s.finite_toSet
  have : FiniteDimensional ℂ S_words :=
    OMA.P_mo_73976.blockSub_finiteDimensional r (L + 1) _
  let BigBase : Submodule ℂ H :=
    ⨆ (q : Fin (M + 1)), S_words.map ((a ^ (q : ℕ) : U H).toLinearMap)
  have : FiniteDimensional ℂ BigBase := Submodule.finiteDimensional_iSup _
  let W : Submodule ℂ H :=
    ⨆ (t : Fin (M + 1)),
      (OMA.P_mo_73976.blockSub r (4 * k + 5) BigBase).map ((a ^ (t : ℕ) : U H).toLinearMap)
  have (m : ℕ) : FiniteDimensional ℂ (OMA.P_mo_73976.blockSub r m BigBase) :=
    OMA.P_mo_73976.blockSub_finiteDimensional r m BigBase
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_iSup _
  have hW_sub : ∀ (m : ℕ), m ≤ 4 * k + 5 → ∀ (t : ℕ) (ht : t ≤ M),
      (OMA.P_mo_73976.blockSub r m BigBase).map ((a ^ t : U H).toLinearMap) ≤ W := by
    intro m hm t ht x hx
    refine Submodule.mem_iSup_of_mem ⟨t, Nat.lt_succ_of_le ht⟩ ?_
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨y, OMA.P_mo_73976.blockSub_mono r hm BigBase hy, rfl⟩
  have ha_mem_BigBase : ∀ {z : H}, z ∈ S_words → ∀ (q : ℕ), q ≤ M → (a ^ q) z ∈ BigBase := by
    intro z hz q hq
    refine Submodule.mem_iSup_of_mem ⟨q, Nat.lt_succ_of_le hq⟩ ?_
    exact ⟨z, hz, rfl⟩
  have hB0_ex : ∃ B0 : U ↥W, ∀ v ∈ BigBase, ∀ (hvW : v ∈ W) (hbW : b v ∈ W),
      B0 ⟨v, hvW⟩ = ⟨b v, hbW⟩ := by
    have hSW : BigBase ≤ W := fun x hx => by
      have h1 := hW_sub 0 (by omega) 0 (Nat.zero_le M)
      exact h1 ⟨x, hx, by simp⟩
    have hTW : ∀ x ∈ BigBase, b x ∈ W := fun x hx =>
      hW_sub 1 (by omega) 0 (Nat.zero_le M)
        ⟨b x, OMA.P_mo_73976.blockSub_step_mem r 0 BigBase hx (.inl true) true, rfl⟩
    obtain ⟨B0, hB0'⟩ := OMA.P_mo_73976.extend_unitary_on W b BigBase hSW hTW
    exact ⟨B0, fun v hv hvW _ => hB0' v hv hvW⟩
  obtain ⟨B0, hB0⟩ := hB0_ex
  let GoodSlice (t : Fin (M + 1)) : Submodule ℂ H :=
    (OMA.P_mo_73976.blockSub r (4 * k + 4) BigBase).map ((a ^ (t : ℕ) : U H).toLinearMap)
  have hC_ex : ∀ (i : Fin k) (t : Fin (M + 1)), ∃ U_c : U ↥W,
      ∀ v ∈ GoodSlice t, ∀ (hvW : v ∈ W)
        (hTvW : ((a ^ (t : ℕ) * r (.inr (i, false)) * (a ^ (t : ℕ))⁻¹) v) ∈ W),
      U_c ⟨v, hvW⟩ = ⟨(a ^ (t : ℕ) * r (.inr (i, false)) * (a ^ (t : ℕ))⁻¹) v, hTvW⟩ := by
    intro i t
    have hSW : GoodSlice t ≤ W := hW_sub (4 * k + 4) (by omega) t.val (Nat.le_of_lt_succ t.isLt)
    have hTW : ∀ v ∈ GoodSlice t, (a ^ (t : ℕ) * r (.inr (i, false)) * (a ^ (t : ℕ))⁻¹) v ∈ W := by
      rintro v ⟨u, hu, rfl⟩
      change (a ^ (t : ℕ) * r (.inr (i, false)) * (a ^ (t : ℕ))⁻¹) ((a ^ (t : ℕ)) u) ∈ W
      have heq : (a ^ (t : ℕ) * r (.inr (i, false)) * (a ^ (t : ℕ))⁻¹) ((a ^ (t : ℕ)) u) =
          (a ^ (t : ℕ)) (r (.inr (i, false)) u) := by
        simp [mul_assoc]
      rw [heq]
      exact hW_sub (4 * k + 5) le_rfl t.val (Nat.le_of_lt_succ t.isLt)
        ⟨r (.inr (i, false)) u,
          OMA.P_mo_73976.blockSub_step_mem r (4 * k + 4) BigBase hu (.inr (i, false)) true, rfl⟩
    obtain ⟨U_c, hU_c⟩ := OMA.P_mo_73976.extend_unitary_on W _ (GoodSlice t) hSW hTW
    refine ⟨U_c, fun v hv hvW hTvW => ?_⟩
    rw [hU_c v hv hvW]
  have hD_ex : ∀ (i : Fin k) (t : Fin (M + 1)), ∃ U_d : U ↥W,
      ∀ v ∈ GoodSlice t, ∀ (hvW : v ∈ W)
        (hTvW : ((a ^ (t : ℕ) * r (.inr (i, true)) * (a ^ (t : ℕ))⁻¹) v) ∈ W),
      U_d ⟨v, hvW⟩ = ⟨(a ^ (t : ℕ) * r (.inr (i, true)) * (a ^ (t : ℕ))⁻¹) v, hTvW⟩ := by
    intro i t
    have hSW : GoodSlice t ≤ W := hW_sub (4 * k + 4) (by omega) t.val (Nat.le_of_lt_succ t.isLt)
    have hTW : ∀ v ∈ GoodSlice t, (a ^ (t : ℕ) * r (.inr (i, true)) * (a ^ (t : ℕ))⁻¹) v ∈ W := by
      rintro v ⟨u, hu, rfl⟩
      change (a ^ (t : ℕ) * r (.inr (i, true)) * (a ^ (t : ℕ))⁻¹) ((a ^ (t : ℕ)) u) ∈ W
      have heq : (a ^ (t : ℕ) * r (.inr (i, true)) * (a ^ (t : ℕ))⁻¹) ((a ^ (t : ℕ)) u) =
          (a ^ (t : ℕ)) (r (.inr (i, true)) u) := by
        simp [mul_assoc]
      rw [heq]
      exact hW_sub (4 * k + 5) le_rfl t.val (Nat.le_of_lt_succ t.isLt)
        ⟨r (.inr (i, true)) u,
          OMA.P_mo_73976.blockSub_step_mem r (4 * k + 4) BigBase hu (.inr (i, true)) true, rfl⟩
    obtain ⟨U_d, hU_d⟩ := OMA.P_mo_73976.extend_unitary_on W _ (GoodSlice t) hSW hTW
    refine ⟨U_d, fun v hv hvW hTvW => ?_⟩
    rw [hU_d v hv hvW]
  choose C_half hC_half using hC_ex
  choose D_half hD_half using hD_ex
  let C (i : Fin k) (t : Fin P) : U ↥W :=
    if ht : t.val ≤ M then C_half i ⟨t.val, Nat.lt_succ_of_le ht⟩
    else D_half i.rev ⟨2 * M + 1 - t.val, by omega⟩
  let D (i : Fin k) (t : Fin P) : U ↥W :=
    if ht : t.val ≤ M then D_half i ⟨t.val, Nat.lt_succ_of_le ht⟩
    else C_half i.rev ⟨2 * M + 1 - t.val, by omega⟩
  let R_nat (n : ℕ) : U ↥W :=
    if hn : n < P then OMA.P_mo_73976.rSlice (fun i => C i ⟨n, hn⟩) (fun i => D i ⟨n, hn⟩)
    else 1
  let B_nat := OMA.P_mo_73976.bNat R_nat B0
  let B (t : Fin P) : U ↥W := B_nat t.val
  have hB_nat_symm : ∀ j ≤ M + 1, B_nat (M + 1 + j) = B_nat (M + 1 - j) := by
    refine OMA.P_mo_73976.bNat_symm M R_nat B0 ?_
    intro j hj
    have h1 : M + 1 + j < P := by omega
    have h2 : M - j < P := by omega
    have hnot : ¬ (M + 1 + j ≤ M) := by omega
    have hle : M - j ≤ M := Nat.sub_le M j
    simp only [R_nat, dif_pos h1, dif_pos h2, C, D, dif_neg hnot, dif_pos hle]
    have hidx : 2 * M + 1 - (M + 1 + j) = M - j := by omega
    simp_rw [hidx]
    exact OMA.P_mo_73976.rSlice_swap_rev
      (fun i => C_half i ⟨M - j, Nat.lt_succ_of_le hle⟩)
      (fun i => D_half i ⟨M - j, Nat.lt_succ_of_le hle⟩)
  have hB_succ : ∀ t : Fin P, B (t + 1) = (R_nat t.val)⁻¹ * B t := by
    intro t
    by_cases ht : t.val + 1 < P
    · have hval : (t + 1).val = t.val + 1 := by
        change (t.val + 1 % P) % P = t.val + 1
        have hP : 1 < P := by omega
        rw [Nat.mod_eq_of_lt hP, Nat.mod_eq_of_lt ht]
      simp only [B, hval, B_nat, OMA.P_mo_73976.bNat]
    · have htlast : t.val = 2 * M + 1 := by omega
      have hval : (t + 1).val = 0 := by
        change (t.val + 1 % P) % P = 0
        have hP : 1 < P := by omega
        rw [Nat.mod_eq_of_lt hP, htlast]
        have : 2 * M + 1 + 1 = P := by omega
        rw [this, Nat.mod_self]
      have hsymm := hB_nat_symm (M + 1) le_rfl
      have hP_eq : M + 1 + (M + 1) = t.val + 1 := by omega
      have h0_eq : M + 1 - (M + 1) = 0 := by omega
      rw [hP_eq, h0_eq] at hsymm
      change B_nat (t + 1).val = (R_nat t.val)⁻¹ * B_nat t.val
      rw [hval, ← hsymm, show B_nat (t.val + 1) = (R_nat t.val)⁻¹ * B_nat t.val from rfl]
  let V := PiLp 2 (fun _ : Fin P => ↥W)
  have : FiniteDimensional ℂ V :=
    LinearEquiv.finiteDimensional (WithLp.linearEquiv 2 ℂ (Fin P → ↥W)).symm
  let u : Gen k → U V := fun g =>
    match g with
    | .inl false => OMA.P_mo_73976.shiftEquiv P ↥W
    | .inl true => OMA.P_mo_73976.diagEquivHom ↥W B
    | .inr (i, false) => OMA.P_mo_73976.diagEquivHom ↥W (C i)
    | .inr (i, true) => OMA.P_mo_73976.diagEquivHom ↥W (D i)
  have hu_surf : surface u := by
    unfold surface R pairComm
    have hRu : (List.ofFn (fun i : Fin k =>
        u (.inr (i, false)) * u (.inr (i, true)) *
          (u (.inr (i, false)))⁻¹ * (u (.inr (i, true)))⁻¹)).prod =
        OMA.P_mo_73976.diagEquivHom ↥W (fun t => R_nat t.val) := by
      have h1 : (fun i : Fin k =>
          u (.inr (i, false)) * u (.inr (i, true)) *
            (u (.inr (i, false)))⁻¹ * (u (.inr (i, true)))⁻¹) =
          (fun i : Fin k => OMA.P_mo_73976.diagEquivHom ↥W
            (fun t => C i t * D i t * (C i t)⁻¹ * (D i t)⁻¹)) := by
        funext i
        simp only [u, ← map_inv, ← map_mul]
        rfl
      have h2 : List.map (fun i : Fin k => OMA.P_mo_73976.diagEquivHom ↥W
            (fun t => C i t * D i t * (C i t)⁻¹ * (D i t)⁻¹)) (List.finRange k) =
          List.map (OMA.P_mo_73976.diagEquivHom ↥W)
            (List.map (fun i t => C i t * D i t * (C i t)⁻¹ * (D i t)⁻¹) (List.finRange k)) := by
        rw [List.map_map]; rfl
      rw [h1, OMA.P_mo_73976.list_ofFn_eq_map_finRange, h2,
        ← map_list_prod (OMA.P_mo_73976.diagEquivHom ↥W)]
      congr 1
      funext t
      have ht : t.val < P := t.isLt
      simp only [R_nat, dif_pos ht, OMA.P_mo_73976.rSlice, OMA.P_mo_73976.list_ofFn_eq_map_finRange]
      have h3 : List.map (Pi.evalMonoidHom (fun _ : Fin P => U ↥W) t)
            (List.map (fun i t => C i t * D i t * (C i t)⁻¹ * (D i t)⁻¹) (List.finRange k)) =
          List.map (fun i => C i t * D i t * (C i t)⁻¹ * (D i t)⁻¹) (List.finRange k) := by
        rw [List.map_map]; rfl
      rw [← h3, ← map_list_prod (Pi.evalMonoidHom (fun _ : Fin P => U ↥W) t)]
      rfl
    rw [hRu]
    simp only [u]
    rw [mul_assoc, OMA.P_mo_73976.shift_mul_diag, ← mul_assoc, ← map_mul]
    congr 2
    funext t
    change R_nat t.val * B (t + 1) = B t
    rw [hB_succ t, ← mul_assoc, mul_inv_cancel, one_mul]
  have hB_agree : ∀ (t : ℕ) (ht : t ≤ M) (z : H) (hz : z ∈ S_words)
      (hzW : (a ^ t) z ∈ W) (hbW : (a ^ t) (b z) ∈ W),
      B ⟨t, by omega⟩ ⟨(a ^ t) z, hzW⟩ = ⟨(a ^ t) (b z), hbW⟩ := by
    intro t ht z hz hzW hbW
    have hstep_ind : ∀ (s_idx : ℕ) (hs : s_idx ≤ t)
        (h_lhs : (a ^ t) z ∈ W)
        (h_rhs : (a ^ s_idx) (b ((a ^ (t - s_idx)) z)) ∈ W),
        B_nat s_idx ⟨(a ^ t) z, h_lhs⟩ = ⟨(a ^ s_idx) (b ((a ^ (t - s_idx)) z)), h_rhs⟩ := by
      intro s_idx hs
      induction s_idx with
      | zero =>
        intro h_lhs h_rhs
        simp only [Nat.sub_zero, pow_zero, LinearIsometryEquiv.coe_one, id_eq] at h_rhs ⊢
        exact hB0 ((a ^ t) z) (ha_mem_BigBase hz t ht) h_lhs h_rhs
      | succ s_idx ih =>
        intro h_lhs h_rhs
        have hs_lt : s_idx < t := hs
        have hs_le : s_idx ≤ t := Nat.le_of_lt hs_lt
        have hsM : s_idx ≤ M := le_trans hs_le ht
        have hsP : s_idx < P := by omega
        have h_prev_mem : (a ^ (t - s_idx)) z ∈ BigBase :=
          ha_mem_BigBase hz (t - s_idx) (by omega)
        have h_b_mem : b ((a ^ (t - s_idx)) z) ∈ OMA.P_mo_73976.blockSub r 1 BigBase :=
          OMA.P_mo_73976.blockSub_step_mem r 0 BigBase h_prev_mem (.inl true) true
        have h_prev_W : (a ^ s_idx) (b ((a ^ (t - s_idx)) z)) ∈ W :=
          hW_sub 1 (by omega) s_idx hsM ⟨_, h_b_mem, rfl⟩
        rw [show B_nat (s_idx + 1) = (R_nat s_idx)⁻¹ * B_nat s_idx from rfl]
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, ih hs_le h_lhs h_prev_W]
        simp only [R_nat, dif_pos hsP, C, D, dif_pos hsM]
        rw [OMA.P_mo_73976.rSlice_inv_eq_rev_map]
        have h_R_inv_eq :
            (((List.finRange k).reverse.map (fun i => r (.inr (i, true)) * r (.inr (i, false)) *
              (r (.inr (i, true)))⁻¹ * (r (.inr (i, false)))⁻¹)).prod) = (R r)⁻¹ := by
          unfold R pairComm
          exact (OMA.P_mo_73976.rSlice_inv_eq_rev_map (fun i => r (.inr (i, false)))
            (fun i => r (.inr (i, true)))).symm
        have h_surf_step : (a ^ s_idx) ((R r)⁻¹ (b ((a ^ (t - s_idx)) z))) =
            (a ^ (s_idx + 1)) (b ((a ^ (t - (s_idx + 1))) z)) := by
          have hsub : t - s_idx = (t - (s_idx + 1)) + 1 := by omega
          have hsurf' : (R r)⁻¹ * (b * a) = a * b := by
            calc (R r)⁻¹ * (b * a) = (R r)⁻¹ * (R r * a * b) := by rw [hsurf]
              _ = a * b := by group
          calc (a ^ s_idx) ((R r)⁻¹ (b ((a ^ (t - s_idx)) z)))
              = (a ^ s_idx) ((R r)⁻¹ (b (a ((a ^ (t - (s_idx + 1))) z)))) := by
                rw [hsub, pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
            _ = (a ^ s_idx) (((R r)⁻¹ * (b * a)) ((a ^ (t - (s_idx + 1))) z)) := rfl
            _ = (a ^ s_idx) ((a * b) ((a ^ (t - (s_idx + 1))) z)) := by rw [hsurf']
            _ = (a ^ (s_idx + 1)) (b ((a ^ (t - (s_idx + 1))) z)) := by
                rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]; rfl
        have h_res_W : (a ^ s_idx)
            (((List.finRange k).reverse.map (fun i => r (.inr (i, true)) * r (.inr (i, false)) *
              (r (.inr (i, true)))⁻¹ * (r (.inr (i, false)))⁻¹)).prod
              (b ((a ^ (t - s_idx)) z))) ∈ W := by
          rw [h_R_inv_eq, h_surf_step]
          exact h_rhs
        have h_rslice := OMA.P_mo_73976.rSlice_inv_agree r BigBase W s_idx
          (fun i => C_half i ⟨s_idx, Nat.lt_succ_of_le hsM⟩)
          (fun i => D_half i ⟨s_idx, Nat.lt_succ_of_le hsM⟩)
          (fun m hm => hW_sub m hm s_idx hsM)
          (fun i v hv hvW hTvW => hC_half i ⟨s_idx, Nat.lt_succ_of_le hsM⟩ v hv hvW hTvW)
          (fun i v hv hvW hTvW => hD_half i ⟨s_idx, Nat.lt_succ_of_le hsM⟩ v hv hvW hTvW)
          (List.finRange k).reverse 1 (by simp; omega) (b ((a ^ (t - s_idx)) z)) h_b_mem h_prev_W h_res_W
        rw [h_rslice]
        ext
        dsimp only
        rw [h_R_inv_eq, h_surf_step]
    have hbW' : (a ^ t) (b ((a ^ (t - t)) z)) ∈ W := by simpa using hbW
    simpa [B] using hstep_ind t le_rfl hzW hbW'
  have hS_words_in_Good : ∀ (t : ℕ) (ht : t ≤ M) {z : H}, z ∈ S_words →
      (a ^ t) z ∈ GoodSlice ⟨t, Nat.lt_succ_of_le ht⟩ := by
    intro t ht z hz
    have hzB : z ∈ OMA.P_mo_73976.blockSub r 0 BigBase := ha_mem_BigBase hz 0 (Nat.zero_le M)
    exact ⟨z, OMA.P_mo_73976.blockSub_mono r (Nat.zero_le (4 * k + 4)) BigBase hzB, rfl⟩
  have hS_words_in_W : ∀ (t : ℕ) (ht : t ≤ M) {z : H}, z ∈ S_words → (a ^ t) z ∈ W := by
    intro t ht z hz
    exact hW_sub (4 * k + 4) (by omega) t ht (hS_words_in_Good t ht hz)
  let cN : ℂ := ((1 / Real.sqrt N : ℝ) : ℂ)
  let j : H → V := fun x =>
    if hx : x ∈ s then
      WithLp.toLp 2 (fun t : Fin P =>
        if ht : L ≤ t.val ∧ t.val < L + N then
          cN • ⟨(a ^ t.val) x,
            hS_words_in_W t.val (by omega)
              (OMA.P_mo_73976.blockSub_mono r (Nat.zero_le _) _ (Submodule.subset_span hx))⟩
        else 0)
    else 0
  have hnorm_j : ∀ x ∈ s, ‖j x‖ = 1 := by
    intro x hx
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
    simp only [j, dif_pos hx, PiLp.toLp_apply]
    have hsum : (∑ t : Fin P,
        ‖if ht : L ≤ t.val ∧ t.val < L + N then
            cN • (⟨(a ^ t.val) x,
              hS_words_in_W t.val (by omega)
                (OMA.P_mo_73976.blockSub_mono r (Nat.zero_le _) _ (Submodule.subset_span hx))⟩ : ↥W)
          else 0‖ ^ 2) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin P => L ≤ t.val ∧ t.val < L + N),
          ((1 / (N : ℝ)) : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : L ≤ t.val ∧ t.val < L + N
      · rw [dif_pos ht, if_pos ht, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        change (1 / Real.sqrt N * ‖(a ^ t.val) x‖) ^ 2 = 1 / (N : ℝ)
        rw [LinearIsometryEquiv.norm_map, hs x hx, mul_one, div_pow, one_pow,
          Real.sq_sqrt (by positivity)]
      · rw [dif_neg ht, if_neg ht, norm_zero, sq, mul_zero]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun t : Fin P => L ≤ t.val ∧ t.val < L + N)).card = N := by
      refine Finset.card_eq_of_bijective
        (fun i hi => ⟨L + i, by omega⟩) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht
        refine ⟨t.val - L, by omega, ?_⟩
        ext; simp; omega
      · intro i _
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp; omega⟩
      · intro i j _ _ hij
        have := congr_arg Fin.val hij
        simp only at this
        omega
    rw [hcard]
    have hNne : (N : ℝ) ≠ 0 := by positivity
    field_simp
  have hlift_good : ∀ (L' : List (Gen k × Bool)), L'.length ≤ L → ∀ y ∈ s,
      ∀ (t : Fin P), L + L'.length ≤ t.val → t.val + L'.length < L + N →
      ∀ (hzW : (a ^ t.val) (FreeGroup.lift r (FreeGroup.mk L') y) ∈ W),
      (FreeGroup.lift u (FreeGroup.mk L') (j y)) t =
        cN • ⟨(a ^ t.val) (FreeGroup.lift r (FreeGroup.mk L') y), hzW⟩ := by
    intro L'
    induction L' with
    | nil =>
      intro _ y hy t ht1 ht2 hzW
      simp only [List.length_nil, add_zero] at ht1 ht2
      simp only [← FreeGroup.one_eq_mk, map_one, LinearIsometryEquiv.coe_one, id_eq]
      ext
      change ((j y) t).val = (cN • ⟨(a ^ t.val) y, hzW⟩ : ↥W).val
      simp only [j, dif_pos hy]
      change ((if ht : L ≤ t.val ∧ t.val < L + N then
        cN • (⟨(a ^ t.val) y, hS_words_in_W t.val (by omega)
          (OMA.P_mo_73976.blockSub_mono r (Nat.zero_le _) _ (Submodule.subset_span hy))⟩ : ↥W)
        else 0) : ↥W).val = _
      rw [dif_pos ⟨ht1, ht2⟩]
    | cons hd tl ih =>
      intro hlen y hy t ht1 ht2 hzW
      simp only [List.length_cons] at hlen ht1 ht2
      let z := FreeGroup.lift r (FreeGroup.mk tl) y
      have hz_block : z ∈ OMA.P_mo_73976.blockSub r tl.length (Submodule.span ℂ (s : Set H)) :=
        OMA.P_mo_73976.lift_mk_mem_blockSub r _ tl (Submodule.subset_span hy)
      have hz_S : z ∈ S_words :=
        OMA.P_mo_73976.blockSub_mono r (by omega) _ hz_block
      have htl_len : tl.length ≤ L := by omega
      rw [FreeGroup.lift_mk, List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      have hlift_tl : FreeGroup.lift u (FreeGroup.mk tl) (j y) =
          (List.map (fun x => cond x.2 (u x.1) (u x.1)⁻¹) tl).prod (j y) := rfl
      rcases hd with ⟨g, dir⟩
      have h_rhs_r : FreeGroup.lift r (FreeGroup.mk ((g, dir) :: tl)) y =
          cond dir (r g) (r g)⁻¹ z := by
        rw [FreeGroup.lift_mk, List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply]
        rfl
      rcases g with (b_flag | ⟨i, cd_flag⟩)
      · cases b_flag
        · -- g = .inl false (a)
          cases dir
          · -- dir = false (a⁻¹)
            have ht_sub_eq : t - 1 = ⟨t.val - 1, by omega⟩ := by
              refine (eq_sub_iff_add_eq.mpr ?_).symm
              ext
              change (t.val - 1 + 1 % P) % P = t.val
              have hP1 : 1 < P := by omega
              rw [Nat.mod_eq_of_lt hP1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt t.isLt]
            have ht_sub : (t - 1).val = t.val - 1 := congr_arg Fin.val ht_sub_eq
            have hz_prev_W : (a ^ (t - 1).val) z ∈ W :=
              hS_words_in_W (t - 1).val (by omega) hz_S
            have ih_prev := ih htl_len y hy (t - 1) (by omega) (by omega) hz_prev_W
            rw [← hlift_tl]
            change (OMA.P_mo_73976.shiftEquiv P ↥W).symm
              (FreeGroup.lift u (FreeGroup.mk tl) (j y)) t = _
            change (FreeGroup.lift u (FreeGroup.mk tl) (j y)) (t - 1) = _
            rw [ih_prev]
            ext
            simp only [SetLike.val_smul, h_rhs_r, cond_false]
            congr 1
            have htpos : t.val = (t - 1).val + 1 := by omega
            rw [htpos, pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
            simp [a, z]
          · -- dir = true (a)
            have ht_add : (t + 1).val = t.val + 1 := by
              change (t.val + 1 % P) % P = t.val + 1
              have hP1 : 1 < P := by omega
              rw [Nat.mod_eq_of_lt hP1, Nat.mod_eq_of_lt (by omega)]
            have hz_next_W : (a ^ (t + 1).val) z ∈ W :=
              hS_words_in_W (t + 1).val (by omega) hz_S
            have ih_next := ih htl_len y hy (t + 1) (by omega) (by omega) hz_next_W
            rw [← hlift_tl]
            change (OMA.P_mo_73976.shiftEquiv P ↥W)
              (FreeGroup.lift u (FreeGroup.mk tl) (j y)) t = _
            change (FreeGroup.lift u (FreeGroup.mk tl) (j y)) (t + 1) = _
            rw [ih_next]
            ext
            simp only [SetLike.val_smul, h_rhs_r, cond_true]
            congr 1
            rw [ht_add, pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
        · -- g = .inl true (b)
          have hz_W : (a ^ t.val) z ∈ W := hS_words_in_W t.val (by omega) hz_S
          have ih_t := ih htl_len y hy t (by omega) (by omega) hz_W
          rw [← hlift_tl]
          cases dir
          · -- dir = false (b⁻¹)
            change (B t)⁻¹ ((FreeGroup.lift u (FreeGroup.mk tl) (j y)) t) = _
            rw [ih_t, map_smul]
            congr 1
            have hz'_block : b⁻¹ z ∈ OMA.P_mo_73976.blockSub r (tl.length + 1) (Submodule.span ℂ (s : Set H)) :=
              OMA.P_mo_73976.blockSub_step_mem r tl.length _ hz_block (.inl true) false
            have hz'_S : b⁻¹ z ∈ S_words :=
              OMA.P_mo_73976.blockSub_mono r (by omega) _ hz'_block
            have hz'_W : (a ^ t.val) (b⁻¹ z) ∈ W := hS_words_in_W t.val (by omega) hz'_S
            have hfwd := hB_agree t.val (by omega) (b⁻¹ z) hz'_S hz'_W (by simpa [b] using hz_W)
            have hfwd' : B ⟨t.val, by omega⟩ ⟨(a ^ t.val) (b⁻¹ z), hz'_W⟩ = ⟨(a ^ t.val) z, hz_W⟩ := by
              rw [hfwd]
              ext
              simp [b]
            have hfin : (⟨t.val, by omega⟩ : Fin P) = t := Fin.ext rfl
            rw [hfin] at hfwd'
            have hinv' : (B t)⁻¹ ⟨(a ^ t.val) z, hz_W⟩ = ⟨(a ^ t.val) (b⁻¹ z), hz'_W⟩ := by
              rw [← hfwd']
              exact LinearIsometryEquiv.symm_apply_apply (B t) _
            rw [hinv']
            ext
            dsimp only
            rw [h_rhs_r]
            rfl
          · -- dir = true (b)
            change B t ((FreeGroup.lift u (FreeGroup.mk tl) (j y)) t) = _
            rw [ih_t, map_smul]
            congr 1
            have hres : (a ^ t.val) (b z) ∈ W := by simpa [z, h_rhs_r, b] using hzW
            have hfwd := hB_agree t.val (by omega) z hz_S hz_W hres
            have hfin : (⟨t.val, by omega⟩ : Fin P) = t := Fin.ext rfl
            rw [hfin] at hfwd
            rw [hfwd]
            ext
            dsimp only
            rw [h_rhs_r]
            rfl
      · -- g = .inr (i, cd_flag)
        have hz_W : (a ^ t.val) z ∈ W := hS_words_in_W t.val (by omega) hz_S
        have ih_t := ih htl_len y hy t (by omega) (by omega) hz_W
        rw [← hlift_tl]
        have htM : t.val ≤ M := by omega
        cases cd_flag
        · -- c_i
          cases dir
          · -- dir = false (c_i⁻¹)
            change (C i t)⁻¹ ((FreeGroup.lift u (FreeGroup.mk tl) (j y)) t) = _
            rw [ih_t, map_smul]
            congr 1
            have hz'_block : (r (.inr (i, false)))⁻¹ z ∈
                OMA.P_mo_73976.blockSub r (tl.length + 1) (Submodule.span ℂ (s : Set H)) :=
              OMA.P_mo_73976.blockSub_step_mem r tl.length _ hz_block (.inr (i, false)) false
            have hz'_S : (r (.inr (i, false)))⁻¹ z ∈ S_words :=
              OMA.P_mo_73976.blockSub_mono r (by omega) _ hz'_block
            have hz'_W : (a ^ t.val) ((r (.inr (i, false)))⁻¹ z) ∈ W :=
              hS_words_in_W t.val htM hz'_S
            have hC_eq : C i t = C_half i ⟨t.val, Nat.lt_succ_of_le htM⟩ := dif_pos htM
            rw [hC_eq]
            have hinv_eq := OMA.P_mo_73976.inv_agree_of_fwd W (C_half i ⟨t.val, Nat.lt_succ_of_le htM⟩)
              (a ^ t.val * r (.inr (i, false)) * (a ^ t.val)⁻¹) (GoodSlice ⟨t.val, Nat.lt_succ_of_le htM⟩)
              (hC_half i ⟨t.val, Nat.lt_succ_of_le htM⟩) hz_W
              (by
                have heq : (a ^ t.val * r (.inr (i, false)) * (a ^ t.val)⁻¹)⁻¹ ((a ^ t.val) z) =
                    (a ^ t.val) ((r (.inr (i, false)))⁻¹ z) := by simp [mul_assoc]
                rw [heq]
                exact hS_words_in_Good t.val htM hz'_S)
              (by
                have heq : (a ^ t.val * r (.inr (i, false)) * (a ^ t.val)⁻¹)⁻¹ ((a ^ t.val) z) =
                    (a ^ t.val) ((r (.inr (i, false)))⁻¹ z) := by simp [mul_assoc]
                rw [heq]
                exact hz'_W)
            rw [hinv_eq]
            ext
            dsimp only
            rw [h_rhs_r]
            simp [z, mul_assoc]
          · -- dir = true (c_i)
            change C i t ((FreeGroup.lift u (FreeGroup.mk tl) (j y)) t) = _
            rw [ih_t, map_smul]
            congr 1
            have hC_eq : C i t = C_half i ⟨t.val, Nat.lt_succ_of_le htM⟩ := dif_pos htM
            rw [hC_eq]
            have hres : (a ^ t.val * r (.inr (i, false)) * (a ^ t.val)⁻¹) ((a ^ t.val) z) ∈ W := by
              have heq : (a ^ t.val * r (.inr (i, false)) * (a ^ t.val)⁻¹) ((a ^ t.val) z) =
                  (a ^ t.val) (r (.inr (i, false)) z) := by simp [mul_assoc]
              rw [heq]
              simpa [z, h_rhs_r] using hzW
            rw [hC_half i ⟨t.val, Nat.lt_succ_of_le htM⟩ ((a ^ t.val) z) (hS_words_in_Good t.val htM hz_S) hz_W hres]
            ext
            dsimp only
            rw [h_rhs_r]
            simp [z, mul_assoc]
        · -- d_i
          cases dir
          · -- dir = false (d_i⁻¹)
            change (D i t)⁻¹ ((FreeGroup.lift u (FreeGroup.mk tl) (j y)) t) = _
            rw [ih_t, map_smul]
            congr 1
            have hz'_block : (r (.inr (i, true)))⁻¹ z ∈
                OMA.P_mo_73976.blockSub r (tl.length + 1) (Submodule.span ℂ (s : Set H)) :=
              OMA.P_mo_73976.blockSub_step_mem r tl.length _ hz_block (.inr (i, true)) false
            have hz'_S : (r (.inr (i, true)))⁻¹ z ∈ S_words :=
              OMA.P_mo_73976.blockSub_mono r (by omega) _ hz'_block
            have hz'_W : (a ^ t.val) ((r (.inr (i, true)))⁻¹ z) ∈ W :=
              hS_words_in_W t.val htM hz'_S
            have hD_eq : D i t = D_half i ⟨t.val, Nat.lt_succ_of_le htM⟩ := dif_pos htM
            rw [hD_eq]
            have hinv_eq := OMA.P_mo_73976.inv_agree_of_fwd W (D_half i ⟨t.val, Nat.lt_succ_of_le htM⟩)
              (a ^ t.val * r (.inr (i, true)) * (a ^ t.val)⁻¹) (GoodSlice ⟨t.val, Nat.lt_succ_of_le htM⟩)
              (hD_half i ⟨t.val, Nat.lt_succ_of_le htM⟩) hz_W
              (by
                have heq : (a ^ t.val * r (.inr (i, true)) * (a ^ t.val)⁻¹)⁻¹ ((a ^ t.val) z) =
                    (a ^ t.val) ((r (.inr (i, true)))⁻¹ z) := by simp [mul_assoc]
                rw [heq]
                exact hS_words_in_Good t.val htM hz'_S)
              (by
                have heq : (a ^ t.val * r (.inr (i, true)) * (a ^ t.val)⁻¹)⁻¹ ((a ^ t.val) z) =
                    (a ^ t.val) ((r (.inr (i, true)))⁻¹ z) := by simp [mul_assoc]
                rw [heq]
                exact hz'_W)
            rw [hinv_eq]
            ext
            dsimp only
            rw [h_rhs_r]
            simp [z, mul_assoc]
          · -- dir = true (d_i)
            change D i t ((FreeGroup.lift u (FreeGroup.mk tl) (j y)) t) = _
            rw [ih_t, map_smul]
            congr 1
            have hD_eq : D i t = D_half i ⟨t.val, Nat.lt_succ_of_le htM⟩ := dif_pos htM
            rw [hD_eq]
            have hres : (a ^ t.val * r (.inr (i, true)) * (a ^ t.val)⁻¹) ((a ^ t.val) z) ∈ W := by
              have heq : (a ^ t.val * r (.inr (i, true)) * (a ^ t.val)⁻¹) ((a ^ t.val) z) =
                  (a ^ t.val) (r (.inr (i, true)) z) := by simp [mul_assoc]
              rw [heq]
              simpa [z, h_rhs_r] using hzW
            rw [hD_half i ⟨t.val, Nat.lt_succ_of_le htM⟩ ((a ^ t.val) z) (hS_words_in_Good t.val htM hz_S) hz_W hres]
            ext
            dsimp only
            rw [h_rhs_r]
            simp [z, mul_assoc]
  refine ⟨V, inferInstance, inferInstance, inferInstance, u, j, hu_surf, hnorm_j, ?_⟩
  intro x hx y hy w hw
  have hLw : w.out.length ≤ L := Finset.le_sup (f := fun w : FreeGroup (Gen k) => w.out.length) hw
  let S_win : Finset (Fin P) := Finset.univ.filter (fun t : Fin P => L ≤ t.val ∧ t.val < L + N)
  let S_good : Finset (Fin P) := Finset.univ.filter (fun t : Fin P => 2 * L ≤ t.val ∧ t.val < N)
  let S_bad : Finset (Fin P) := S_win \ S_good
  have hsub : S_good ⊆ S_win := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_univ _, by omega⟩
  have hwin_card : S_win.card = N := by
    refine Finset.card_eq_of_bijective (fun i hi => ⟨L + i, by omega⟩) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht
      exact ⟨t.val - L, by omega, Fin.ext (by simp; omega)⟩
    · intro i _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp; omega⟩
    · intro i j _ _ hij
      have := congr_arg Fin.val hij
      simp only at this
      omega
  have hgood_card : S_good.card = N - 2 * L := by
    refine Finset.card_eq_of_bijective (fun i hi => ⟨2 * L + i, by omega⟩) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht
      exact ⟨t.val - 2 * L, by omega, Fin.ext (by simp; omega)⟩
    · intro i _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp; omega⟩
    · intro i j _ _ hij
      have := congr_arg Fin.val hij
      simp only at this
      omega
  have hbad_card : S_bad.card = 2 * L := by
    rw [Finset.card_sdiff_of_subset hsub, hwin_card, hgood_card]
    omega
  let η : V := FreeGroup.lift u w (j y)
  have hη_norm : ‖η‖ = 1 := by
    simp only [η, LinearIsometryEquiv.norm_map, hnorm_j y hy]
  have h_inner_eq : ⟪j x, η⟫_ℂ = ∑ t ∈ S_good, ⟪(j x) t, η t⟫_ℂ + ∑ t ∈ S_bad, ⟪(j x) t, η t⟫_ℂ := by
    rw [PiLp.inner_apply]
    have hwin_eq : ∑ t : Fin P, ⟪(j x) t, η t⟫_ℂ = ∑ t ∈ S_win, ⟪(j x) t, η t⟫_ℂ := by
      rw [show S_win = Finset.univ.filter (fun t : Fin P => L ≤ t.val ∧ t.val < L + N) from rfl]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : L ≤ t.val ∧ t.val < L + N
      · rw [if_pos ht]
      · rw [if_neg ht]
        have h0 : (j x) t = 0 := by
          change (if hx' : x ∈ s then
            (WithLp.toLp 2 (fun t : Fin P =>
              if ht' : L ≤ t.val ∧ t.val < L + N then _ else 0)) else 0) t = 0
          rw [dif_pos hx]
          change (if ht' : L ≤ t.val ∧ t.val < L + N then _ else 0) = 0
          rw [dif_neg ht]
        rw [h0, inner_zero_left]
    rw [hwin_eq, ← Finset.sum_sdiff hsub, add_comm]
  have hgood_sum : ∑ t ∈ S_good, ⟪(j x) t, η t⟫_ℂ =
      (((N - 2 * L : ℕ) : ℂ) / (N : ℂ)) * ⟪x, FreeGroup.lift r w y⟫_ℂ := by
    have hterm : ∀ t ∈ S_good, ⟪(j x) t, η t⟫_ℂ = (1 / (N : ℂ)) * ⟪x, FreeGroup.lift r w y⟫_ℂ := by
      intro t ht
      rw [Finset.mem_filter] at ht
      have ht_win : L ≤ t.val ∧ t.val < L + N := by omega
      have hxW : (a ^ t.val) x ∈ W :=
        hS_words_in_W t.val (by omega)
          (OMA.P_mo_73976.blockSub_mono r (Nat.zero_le _) _ (Submodule.subset_span hx))
      have hxt : (j x) t = cN • ⟨(a ^ t.val) x, hxW⟩ := by
        simp only [j, dif_pos hx]
        change (if ht' : L ≤ t.val ∧ t.val < L + N then _ else 0) = _
        rw [dif_pos ht_win]
      have hy_block : FreeGroup.lift r (FreeGroup.mk w.out) y ∈
          OMA.P_mo_73976.blockSub r w.out.length (Submodule.span ℂ (s : Set H)) :=
        OMA.P_mo_73976.lift_mk_mem_blockSub r _ w.out (Submodule.subset_span hy)
      have hy_S : FreeGroup.lift r (FreeGroup.mk w.out) y ∈ S_words :=
        OMA.P_mo_73976.blockSub_mono r (by omega) _ hy_block
      have hyW : (a ^ t.val) (FreeGroup.lift r (FreeGroup.mk w.out) y) ∈ W :=
        hS_words_in_W t.val (by omega) hy_S
      have hηt : η t = cN • ⟨(a ^ t.val) (FreeGroup.lift r (FreeGroup.mk w.out) y), hyW⟩ := by
        have hmk : FreeGroup.mk w.out = w := Quot.out_eq w
        have := hlift_good w.out hLw y hy t (by omega) (by omega) hyW
        simpa [η, hmk] using this
      rw [hxt, hηt, inner_smul_left, inner_smul_right]
      have hinner_sub : (⟪(⟨(a ^ t.val) x, hxW⟩ : ↥W),
          ⟨(a ^ t.val) (FreeGroup.lift r (FreeGroup.mk w.out) y), hyW⟩⟫_ℂ) =
          ⟪x, FreeGroup.lift r w y⟫_ℂ := by
        have hmk : FreeGroup.mk w.out = w := Quot.out_eq w
        change ⟪(a ^ t.val) x, (a ^ t.val) (FreeGroup.lift r (FreeGroup.mk w.out) y)⟫_ℂ = _
        rw [LinearIsometryEquiv.inner_map_map, hmk]
      rw [hinner_sub]
      have hcN_conj : starRingEnd ℂ cN * cN = (1 / (N : ℂ)) := by
        simp only [cN, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
        push_cast
        rfl
      rw [← mul_assoc, hcN_conj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hgood_card, nsmul_eq_mul]
    ring
  have hbad_bound : ‖∑ t ∈ S_bad, ⟪(j x) t, η t⟫_ℂ‖ ≤ Real.sqrt ((2 * (L : ℝ)) / N) := by
    calc ‖∑ t ∈ S_bad, ⟪(j x) t, η t⟫_ℂ‖
        ≤ ∑ t ∈ S_bad, ‖⟪(j x) t, η t⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ S_bad, ‖(j x) t‖ * ‖η t‖ :=
          Finset.sum_le_sum fun t _ => norm_inner_le_norm _ _
      _ ≤ Real.sqrt (∑ t ∈ S_bad, ‖(j x) t‖ ^ 2) * Real.sqrt (∑ t ∈ S_bad, ‖η t‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt S_bad _ _
      _ ≤ Real.sqrt ((2 * (L : ℝ)) / N) * 1 := by
          gcongr
          · have h_jx_sq : ∑ t ∈ S_bad, ‖(j x) t‖ ^ 2 = (2 * (L : ℝ)) / N := by
              have hterm : ∀ t ∈ S_bad, ‖(j x) t‖ ^ 2 = (1 / (N : ℝ)) := by
                intro t ht
                rw [Finset.mem_sdiff, Finset.mem_filter] at ht
                have htwin : L ≤ t.val ∧ t.val < L + N := ht.1.2
                simp only [j, dif_pos hx]
                change ‖if ht' : L ≤ t.val ∧ t.val < L + N then
                    cN • (⟨(a ^ t.val) x, _⟩ : ↥W) else 0‖ ^ 2 = 1 / (N : ℝ)
                rw [dif_pos htwin, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                change (1 / Real.sqrt N * ‖(a ^ t.val) x‖) ^ 2 = 1 / (N : ℝ)
                rw [LinearIsometryEquiv.norm_map, hs x hx, mul_one, div_pow, one_pow,
                  Real.sq_sqrt (by positivity)]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, hbad_card, nsmul_eq_mul]
              push_cast
              ring
            rw [h_jx_sq]
          · have h_η_sq : ∑ t ∈ S_bad, ‖η t‖ ^ 2 ≤ 1 := by
              calc ∑ t ∈ S_bad, ‖η t‖ ^ 2
                  ≤ ∑ t : Fin P, ‖η t‖ ^ 2 :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
                _ = ‖η‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin P => ↥W) η).symm
                _ = 1 := by rw [hη_norm, one_pow]
            calc Real.sqrt (∑ t ∈ S_bad, ‖η t‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h_η_sq
              _ = 1 := Real.sqrt_one
      _ = Real.sqrt ((2 * (L : ℝ)) / N) := mul_one _
  have hgood_diff : ‖(((N - 2 * L : ℕ) : ℂ) / (N : ℂ)) * ⟪x, FreeGroup.lift r w y⟫_ℂ -
      ⟪x, FreeGroup.lift r w y⟫_ℂ‖ ≤ (2 * (L : ℝ)) / N := by
    have hcoeff : (((N - 2 * L : ℕ) : ℂ) / (N : ℂ)) - 1 = -((2 * (L : ℝ) : ℝ) : ℂ) / (N : ℂ) := by
      have hcast : ((N - 2 * L : ℕ) : ℂ) = (N : ℂ) - (2 * L : ℂ) := by
        rw [Nat.cast_sub (le_of_lt hN_gt_2L)]
        push_cast
        ring
      rw [hcast]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      push_cast
      ring
    have hsub_eq : (((N - 2 * L : ℕ) : ℂ) / (N : ℂ)) * ⟪x, FreeGroup.lift r w y⟫_ℂ -
        ⟪x, FreeGroup.lift r w y⟫_ℂ =
        ((((N - 2 * L : ℕ) : ℂ) / (N : ℂ)) - 1) * ⟪x, FreeGroup.lift r w y⟫_ℂ := by ring
    rw [hsub_eq, hcoeff, norm_mul]
    have h_inner_norm : ‖⟪x, FreeGroup.lift r w y⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪x, FreeGroup.lift r w y⟫_ℂ‖ ≤ ‖x‖ * ‖FreeGroup.lift r w y‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hs x hx, LinearIsometryEquiv.norm_map, hs y hy, mul_one]
    have h_c_norm : ‖-((2 * (L : ℝ) : ℝ) : ℂ) / (N : ℂ)‖ = (2 * (L : ℝ)) / N := by
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp
    rw [h_c_norm]
    calc (2 * (L : ℝ)) / N * ‖⟪x, FreeGroup.lift r w y⟫_ℂ‖ ≤ (2 * (L : ℝ)) / N * 1 := by gcongr
      _ = (2 * (L : ℝ)) / N := mul_one _
  have h2LN_lt : (2 * (L : ℝ)) / N < δ ^ 2 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hN_mul : 8 * (L : ℝ) + 8 < δ ^ 2 * N := by
      rw [div_lt_iff₀ (by positivity)] at hN_gt
      linarith
    nlinarith
  have hsqrt_lt : Real.sqrt ((2 * (L : ℝ)) / N) < δ / 2 := by
    calc Real.sqrt ((2 * (L : ℝ)) / N) < Real.sqrt (δ ^ 2 / 4) := Real.sqrt_lt_sqrt (by positivity) h2LN_lt
      _ = δ / 2 := by
        rw [show δ ^ 2 / 4 = (δ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hmain_lt : (2 * (L : ℝ)) / N + Real.sqrt ((2 * (L : ℝ)) / N) < ε := by
    have h1 : (2 * (L : ℝ)) / N < δ / 4 := by
      have : δ ^ 2 ≤ δ := by nlinarith
      linarith
    linarith
  calc ‖⟪j x, η⟫_ℂ - ⟪x, FreeGroup.lift r w y⟫_ℂ‖
      = ‖((((N - 2 * L : ℕ) : ℂ) / (N : ℂ)) * ⟪x, FreeGroup.lift r w y⟫_ℂ -
          ⟪x, FreeGroup.lift r w y⟫_ℂ) + ∑ t ∈ S_bad, ⟪(j x) t, η t⟫_ℂ‖ := by
        rw [h_inner_eq, hgood_sum]; ring_nf
    _ ≤ ‖(((N - 2 * L : ℕ) : ℂ) / (N : ℂ)) * ⟪x, FreeGroup.lift r w y⟫_ℂ -
          ⟪x, FreeGroup.lift r w y⟫_ℂ‖ + ‖∑ t ∈ S_bad, ⟪(j x) t, η t⟫_ℂ‖ := norm_add_le _ _
    _ ≤ (2 * (L : ℝ)) / N + Real.sqrt ((2 * (L : ℝ)) / N) := add_le_add hgood_diff hbad_bound
    _ < ε := hmain_lt
