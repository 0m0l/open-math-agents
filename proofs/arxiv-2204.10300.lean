import OMAStatements.S_arxiv_2204_10300
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2204_10300

namespace OMA.P_arxiv_2204_10300

lemma kron_eq {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    kronMat A B = Matrix.kroneckerMap (· * ·) A B := rfl

lemma tr_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : matTrace A = Matrix.trace A := rfl

lemma scal_cancel {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {a b : ℂ}
    {M Q : Matrix ι ι ℂ} (hQ : M * Q = 1) (h : a • M = b • M) : a = b := by
  have h2 : a • (1 : Matrix ι ι ℂ) = b • 1 := by
    rw [← hQ, ← Matrix.smul_mul, ← Matrix.smul_mul, h]
  have := congrFun (congrFun h2 (Classical.arbitrary ι)) (Classical.arbitrary ι)
  simpa using this

lemma kron_proj {G ι₁ ι₂ : Type*} [Group G] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {P : G → Matrix ι₁ ι₁ ℂ} {α : G → G → ℂ} {Q : G → Matrix ι₂ ι₂ ℂ}
    {β : G → G → ℂ} (hP : IsProjRep P α) (hQ : IsProjRep Q β) :
    IsProjRep (kronRep P Q) (fun x y => α x y * β x y) := by
  obtain ⟨a0, ainv, a1, amul⟩ := hP
  obtain ⟨b0, binv, b1, bmul⟩ := hQ
  refine ⟨fun x y => mul_ne_zero (a0 x y) (b0 x y), fun x => ?_, ?_, fun x y => ?_⟩
  · obtain ⟨A, hA1, hA2⟩ := ainv x
    obtain ⟨B, hB1, hB2⟩ := binv x
    refine ⟨Matrix.kroneckerMap (· * ·) A B, ?_, ?_⟩
    · simp only [kronRep, kron_eq]
      rw [← Matrix.mul_kronecker_mul, hA1, hB1, Matrix.one_kronecker_one]
    · simp only [kronRep, kron_eq]
      rw [← Matrix.mul_kronecker_mul, hA2, hB2, Matrix.one_kronecker_one]
  · simp only [kronRep, kron_eq, a1, b1, Matrix.one_kronecker_one]
  · simp only [kronRep, kron_eq, amul, bmul, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Matrix.mul_kronecker_mul]
    rw [mul_comm (β x y)]

lemma proj_unit {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : G → Matrix ι ι ℂ} {α : G → G → ℂ} (h : IsProjRep P α) (x : G) :
    α 1 x = 1 ∧ α x 1 = 1 := by
  obtain ⟨a0, ainv, a1, amul⟩ := h
  obtain ⟨A, hA1, _⟩ := ainv x
  constructor
  · have := amul 1 x
    rw [one_mul, a1, Matrix.one_mul] at this
    exact scal_cancel hA1 (by rw [one_smul]; exact this.symm)
  · have := amul x 1
    rw [mul_one, a1, Matrix.mul_one] at this
    exact scal_cancel hA1 (by rw [one_smul]; exact this.symm)

lemma proj_cocycle {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : G → Matrix ι ι ℂ} {α : G → G → ℂ} (h : IsProjRep P α) (x y z : G) :
    α x y * α (x * y) z = α x (y * z) * α y z := by
  obtain ⟨a0, ainv, a1, amul⟩ := h
  obtain ⟨A, hA, _⟩ := ainv x
  obtain ⟨B, hB, _⟩ := ainv y
  obtain ⟨C, hC, _⟩ := ainv z
  have e1 := amul (x * y) z
  have e2 := amul x (y * z)
  rw [amul x y, mul_assoc x y z] at e1
  rw [amul y z, e1] at e2
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc] at e2
  have key : P x * (P y * P z) * (C * B * A) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P z) C, hC, Matrix.one_mul, ← Matrix.mul_assoc (P y) B, hB,
      Matrix.one_mul, hA]
  have := scal_cancel key e2
  rw [mul_comm (α x y)]; exact this

lemma kron_inv {G ι₁ ι₂ : Type*} [Group G] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {P : G → Matrix ι₁ ι₁ ℂ} {α : G → G → ℂ} {Q : G → Matrix ι₂ ι₂ ℂ}
    (hP : IsProjRep P α) (hQ : IsProjRep Q (fun x y => (α x y)⁻¹)) :
    IsOrdinaryRep (kronRep P Q) := by
  have h := kron_proj hP hQ
  have e : (fun x y => α x y * (α x y)⁻¹) = fun (_ _ : G) => (1 : ℂ) := by
    funext x y; exact mul_inv_cancel₀ (hP.1 x y)
  unfold IsOrdinaryRep
  rw [← e]; exact h

lemma gauge {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    {P : G → Matrix ι ι ℂ} {α : G → G → ℂ} (hP : IsProjRep P α) (μ : G → ℂ) (h1 : μ 1 = 1)
    (h0 : ∀ x, μ x ≠ 0) :
    IsProjRep (fun x => μ x • P x) (fun x y => μ (x * y) * (μ x * μ y)⁻¹ * α x y) := by
  obtain ⟨a0, ainv, a1, amul⟩ := hP
  refine ⟨fun x y => mul_ne_zero (mul_ne_zero (h0 _) (inv_ne_zero (mul_ne_zero (h0 _) (h0 _))))
    (a0 x y), fun x => ?_, ?_, fun x y => ?_⟩
  · obtain ⟨A, hA1, hA2⟩ := ainv x
    refine ⟨(μ x)⁻¹ • A, ?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA1, mul_inv_cancel₀ (h0 x), one_smul]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA2, inv_mul_cancel₀ (h0 x), one_smul]
  · simp only [h1, a1, one_smul]
  · simp only [amul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have := h0 x; have := h0 y
    field_simp

lemma dedek {G : Type*} [Group G] (N H : Subgroup G) [hN : N.Normal] (hNH : N ⊔ H = ⊤)
    (J : Subgroup G) (hNJ : N ≤ J) : N ⊔ (J ⊓ H) = J := by
  apply le_antisymm (sup_le hNJ inf_le_left)
  intro j hj
  have hg : j ∈ N ⊔ H := by rw [hNH]; exact Subgroup.mem_top j
  obtain ⟨n, hn, h, hh, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  have hhJ : h ∈ J := by
    have := J.mul_mem (J.inv_mem (hNJ hn)) hj
    simpa using this
  exact Subgroup.mul_mem_sup hn (Subgroup.mem_inf.mpr ⟨hhJ, hh⟩)

lemma iso_part {G : Type*} [Group G] (N H : Subgroup G) [hN : N.Normal] (hNH : N ⊔ H = ⊤) :
    Nonempty (H ⧸ N.subgroupOf H ≃* G ⧸ N) := by
  let f : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hsurj : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with | H g => ?_
    have hg : g ∈ N ⊔ H := by rw [hNH]; exact Subgroup.mem_top g
    rw [sup_comm] at hg
    obtain ⟨h, hh, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    refine ⟨⟨h, hh⟩, ?_⟩
    show ((h : G) : G ⧸ N) = ((h * n : G) : G ⧸ N)
    rw [QuotientGroup.eq]; simpa using hn
  have hker : f.ker = N.subgroupOf H := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact QuotientGroup.eq_one_iff _
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)⟩

lemma refl_ge {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] (N : Subgroup G)
    (θ : N → ℂ) (P : G → Matrix ι ι ℂ) (α : G → G → ℂ) (hN : N.Normal)
    (hA : IsAssociatedProjRep N θ P α) :
    CentralTripleGe N (⊤ : Subgroup G) θ (fun m => θ ⟨(m : G), m.2⟩)
      P α (fun h => P h.1) (fun h₁ h₂ => α h₁.1 h₂.1) := by
  obtain ⟨⟨a0, ainv, a1, amul⟩, atr, aNm, aα, aC⟩ := hA
  refine ⟨hN, by simp, le_top, ⟨⟨a0, ainv, a1, amul⟩, atr, aNm, aα, aC⟩,
    ⟨⟨fun x y => a0 _ _, fun x => ainv _, a1, fun x y => amul _ _⟩,
      fun n => atr ⟨n.1.1, n.2⟩, fun g n => aNm _ ⟨n.1.1, n.2⟩,
      fun g₁ g₂ n₁ n₂ => aα _ _ ⟨n₁.1.1, n₁.2⟩ ⟨n₂.1.1, n₂.2⟩, fun c hc => aC c.1 ?_⟩,
    fun _ _ => rfl, fun c hc _ => ?_⟩
  · rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro n hn
    have := hc ⟨n, Subgroup.mem_top n⟩ hn
    exact congrArg Subtype.val this
  · obtain ⟨s, hs⟩ := aC c hc
    exact ⟨s, hs, hs⟩

lemma cent_up {G : Type*} [Group G] {N H : Subgroup G} {c : G}
    (hc : c ∈ Subgroup.centralizer (N : Set G)) (hcH : c ∈ H) :
    (⟨c, hcH⟩ : H) ∈ Subgroup.centralizer ((N.subgroupOf H : Subgroup H) : Set H) := by
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro m hm
  apply Subtype.ext
  exact hc m.1 hm

lemma trans_ge {G ι₁ ι₂ ι₃ : Type*} [Group G]
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]
    (N H K : Subgroup G)
    (θ : N → ℂ) (φ : N.subgroupOf H → ℂ) (ψ : N.subgroupOf K → ℂ)
    (P : G → Matrix ι₁ ι₁ ℂ) (α : G → G → ℂ)
    (P' : H → Matrix ι₂ ι₂ ℂ) (α' : H → H → ℂ)
    (P'' : K → Matrix ι₃ ι₃ ℂ) (α'' : K → K → ℂ)
    (hKH : K ≤ H)
    (h1 : CentralTripleGe N H θ φ P α P' α')
    (h2 : CentralTripleGe (N.subgroupOf H) (K.subgroupOf H) φ
          (fun m => ψ ⟨⟨m.1.1.1, m.1.2⟩, m.2⟩) P' α'
          (fun k => P'' ⟨k.1.1, k.2⟩) (fun k₁ k₂ => α'' ⟨k₁.1.1, k₁.2⟩ ⟨k₂.1.1, k₂.2⟩)) :
    CentralTripleGe N K θ ψ P α P'' α'' := by
  obtain ⟨hN, hNH, hCH, hA, hA', hαα', hsc⟩ := h1
  obtain ⟨hN2, hNK2, hCK2, hA2', hA2'', hαα'', hsc2⟩ := h2
  obtain ⟨⟨b0, binv, b1, bmul⟩, btr, bNm, bα, bC⟩ := hA2''
  let lift : K → K.subgroupOf H := fun k => ⟨⟨k.1, hKH k.2⟩, k.2⟩
  have hsup : N ⊔ K = ⊤ := by
    rw [eq_top_iff]; intro g _
    have hg : g ∈ N ⊔ H := by rw [hNH]; exact Subgroup.mem_top g
    have := hN
    obtain ⟨n, hn, h, hh, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    have hh' : (⟨h, hh⟩ : H) ∈ N.subgroupOf H ⊔ K.subgroupOf H := by
      rw [hNK2]; exact Subgroup.mem_top _
    have := hN2
    obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hh'
    have : h = a.1 * b.1 := (congrArg Subtype.val hab).symm
    rw [this, ← mul_assoc]
    exact Subgroup.mul_mem_sup (N.mul_mem hn (Subgroup.mem_subgroupOf.mp ha))
      (Subgroup.mem_subgroupOf.mp hb)
  have hcK : ∀ c ∈ Subgroup.centralizer (N : Set G), c ∈ K := by
    intro c hc
    exact hCK2 (cent_up hc (hCH hc))
  refine ⟨hN, hsup, fun c hc => hcK c hc, hA,
    ⟨⟨fun x y => b0 (lift x) (lift y), fun x => binv (lift x), b1,
      fun x y => bmul (lift x) (lift y)⟩, fun n => btr ⟨lift n.1, n.2⟩,
      fun g n => bNm (lift g) ⟨lift n.1, n.2⟩,
      fun g₁ g₂ n₁ n₂ => bα (lift g₁) (lift g₂) ⟨lift n₁.1, n₁.2⟩ ⟨lift n₂.1, n₂.2⟩,
      fun c hc => bC (lift c) ?_⟩, fun h₁ h₂ => ?_, ?_⟩
  · rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro m hm
    have := hc ⟨m.1.1, m.2⟩ hm
    have h2 := congrArg Subtype.val this
    apply Subtype.ext; apply Subtype.ext
    exact h2
  · exact (hαα' ⟨h₁.1, hKH h₁.2⟩ ⟨h₂.1, hKH h₂.2⟩).trans (hαα'' (lift h₁) (lift h₂))
  · intro c hc hcK'
    obtain ⟨s, hs1, hs2⟩ := hsc c hc (hKH hcK')
    obtain ⟨s', hs1', hs2'⟩ := hsc2 ⟨c, hKH hcK'⟩ (cent_up hc _) hcK'
    refine ⟨s, hs1, ?_⟩
    have : s = s' := scal_cancel (Matrix.mul_one 1) (hs2.symm.trans hs1')
    rw [this]; exact hs2'

end OMA.P_arxiv_2204_10300

namespace OMA.P_arxiv_2204_10300

lemma assoc_prod {K G₁ G₂ ι₁ ι₂ : Type*} [Group K] [Group G₁] [Group G₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (f₁ : K →* G₁) (f₂ : K →* G₂) (N : Subgroup K) (N₁ : Subgroup G₁) (N₂ : Subgroup G₂)
    (hmem : ∀ k, k ∈ N ↔ f₁ k ∈ N₁ ∧ f₂ k ∈ N₂)
    (hl₁ : ∀ a ∈ N₁, ∃ k ∈ N, f₁ k = a) (hl₂ : ∀ a ∈ N₂, ∃ k ∈ N, f₂ k = a)
    (θ₁ : N₁ → ℂ) (θ₂ : N₂ → ℂ) (P₁ : G₁ → Matrix ι₁ ι₁ ℂ) (P₂ : G₂ → Matrix ι₂ ι₂ ℂ)
    (α₁ : G₁ → G₁ → ℂ) (α₂ : G₂ → G₂ → ℂ)
    (h1 : IsAssociatedProjRep N₁ θ₁ P₁ α₁) (h2 : IsAssociatedProjRep N₂ θ₂ P₂ α₂) :
    IsAssociatedProjRep N
      (fun n => θ₁ ⟨f₁ n, ((hmem n).1 n.2).1⟩ * θ₂ ⟨f₂ n, ((hmem n).1 n.2).2⟩)
      (fun k => kronMat (P₁ (f₁ k)) (P₂ (f₂ k)))
      (fun x y => α₁ (f₁ x) (f₁ y) * α₂ (f₂ x) (f₂ y)) := by
  obtain ⟨⟨a0, ainv, a1, amul⟩, atr, aNm, aα, aC⟩ := h1
  obtain ⟨⟨b0, binv, b1, bmul⟩, btr, bNm, bα, bC⟩ := h2
  refine ⟨⟨fun x y => mul_ne_zero (a0 _ _) (b0 _ _), fun x => ?_, ?_, fun x y => ?_⟩,
    fun n => ?_, fun g n => ?_, fun g₁ g₂ n₁ n₂ => ?_, fun c hc => ?_⟩
  · obtain ⟨A, hA1, hA2⟩ := ainv (f₁ x)
    obtain ⟨B, hB1, hB2⟩ := binv (f₂ x)
    refine ⟨Matrix.kroneckerMap (· * ·) A B, ?_, ?_⟩
    · simp only [kron_eq]
      rw [← Matrix.mul_kronecker_mul, hA1, hB1, Matrix.one_kronecker_one]
    · simp only [kron_eq]
      rw [← Matrix.mul_kronecker_mul, hA2, hB2, Matrix.one_kronecker_one]
  · simp only [map_one, a1, b1, kron_eq, Matrix.one_kronecker_one]
  · simp only [map_mul, kron_eq, amul, bmul, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Matrix.mul_kronecker_mul]
    rw [mul_comm (α₂ (f₂ x) (f₂ y))]
  · have e1 := atr ⟨f₁ n, ((hmem n).1 n.2).1⟩
    have e2 := btr ⟨f₂ n, ((hmem n).1 n.2).2⟩
    exact (Matrix.trace_kronecker _ _).trans (congrArg₂ (· * ·) e1 e2)
  · have e1 := aNm (f₁ g) ⟨f₁ n, ((hmem n).1 n.2).1⟩
    have e2 := bNm (f₂ g) ⟨f₂ n, ((hmem n).1 n.2).2⟩
    simp only [map_mul, kron_eq]
    rw [e1.1, e2.1, e1.2, e2.2, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    exact ⟨rfl, rfl⟩
  · simp only [map_mul]
    exact congrArg₂ (· * ·) (aα (f₁ g₁) (f₁ g₂) ⟨f₁ n₁, ((hmem n₁).1 n₁.2).1⟩
      ⟨f₁ n₂, ((hmem n₂).1 n₂.2).1⟩) (bα (f₂ g₁) (f₂ g₂) ⟨f₂ n₁, ((hmem n₁).1 n₁.2).2⟩
      ⟨f₂ n₂, ((hmem n₂).1 n₂.2).2⟩)
  · have hc1 : f₁ c ∈ Subgroup.centralizer (N₁ : Set G₁) := by
      rw [Subgroup.mem_centralizer_iff] at hc ⊢
      intro a ha
      obtain ⟨k, hk, rfl⟩ := hl₁ a ha
      rw [← map_mul, ← map_mul, hc k hk]
    have hc2 : f₂ c ∈ Subgroup.centralizer (N₂ : Set G₂) := by
      rw [Subgroup.mem_centralizer_iff] at hc ⊢
      intro a ha
      obtain ⟨k, hk, rfl⟩ := hl₂ a ha
      rw [← map_mul, ← map_mul, hc k hk]
    obtain ⟨s₁, e1⟩ := aC _ hc1
    obtain ⟨s₂, e2⟩ := bC _ hc2
    refine ⟨s₁ * s₂, ?_⟩
    simp only [kron_eq]
    rw [e1, e2, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]

def pr1 {G₁ G₂ : Type*} [Group G₁] [Group G₂] (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    H₁.prod H₂ →* H₁ where
  toFun h := ⟨h.1.1, h.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def pr2 {G₁ G₂ : Type*} [Group G₁] [Group G₂] (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    H₁.prod H₂ →* H₂ where
  toFun h := ⟨h.1.2, h.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma cent_fst {G₁ G₂ : Type*} [Group G₁] [Group G₂] {N₁ : Subgroup G₁} {N₂ : Subgroup G₂}
    {c : G₁ × G₂} (hc : c ∈ Subgroup.centralizer ((N₁.prod N₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂))) :
    c.1 ∈ Subgroup.centralizer (N₁ : Set G₁) := by
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro n hn
  have := hc (n, 1) (Subgroup.mem_prod.mpr ⟨hn, one_mem _⟩)
  exact congrArg Prod.fst this

lemma cent_snd {G₁ G₂ : Type*} [Group G₁] [Group G₂] {N₁ : Subgroup G₁} {N₂ : Subgroup G₂}
    {c : G₁ × G₂} (hc : c ∈ Subgroup.centralizer ((N₁.prod N₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂))) :
    c.2 ∈ Subgroup.centralizer (N₂ : Set G₂) := by
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro n hn
  have := hc (1, n) (Subgroup.mem_prod.mpr ⟨one_mem _, hn⟩)
  exact congrArg Prod.snd this

lemma prod_ge {G₁ G₂ ι₁ ι₁' ι₂ ι₂' : Type*} [Group G₁] [Group G₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₁'] [DecidableEq ι₁']
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₂'] [DecidableEq ι₂']
    (N₁ H₁ : Subgroup G₁) (N₂ H₂ : Subgroup G₂)
    (θ₁ : N₁ → ℂ) (φ₁ : N₁.subgroupOf H₁ → ℂ)
    (θ₂ : N₂ → ℂ) (φ₂ : N₂.subgroupOf H₂ → ℂ)
    (P₁ : G₁ → Matrix ι₁ ι₁ ℂ) (α₁ : G₁ → G₁ → ℂ)
    (P₁' : H₁ → Matrix ι₁' ι₁' ℂ) (α₁' : H₁ → H₁ → ℂ)
    (P₂ : G₂ → Matrix ι₂ ι₂ ℂ) (α₂ : G₂ → G₂ → ℂ)
    (P₂' : H₂ → Matrix ι₂' ι₂' ℂ) (α₂' : H₂ → H₂ → ℂ)
    (h1 : CentralTripleGe N₁ H₁ θ₁ φ₁ P₁ α₁ P₁' α₁')
    (h2 : CentralTripleGe N₂ H₂ θ₂ φ₂ P₂ α₂ P₂' α₂') :
    CentralTripleGe (N₁.prod N₂) (H₁.prod H₂)
      (fun n => θ₁ ⟨n.1.1, n.2.1⟩ * θ₂ ⟨n.1.2, n.2.2⟩)
      (fun m => φ₁ ⟨⟨m.1.1.1, m.1.2.1⟩, m.2.1⟩ * φ₂ ⟨⟨m.1.1.2, m.1.2.2⟩, m.2.2⟩)
      (extKronRep P₁ P₂) (fun x y => α₁ x.1 y.1 * α₂ x.2 y.2)
      (fun h => kronMat (P₁' ⟨h.1.1, h.2.1⟩) (P₂' ⟨h.1.2, h.2.2⟩))
      (fun h₁ h₂ => α₁' ⟨h₁.1.1, h₁.2.1⟩ ⟨h₂.1.1, h₂.2.1⟩ *
        α₂' ⟨h₁.1.2, h₁.2.2⟩ ⟨h₂.1.2, h₂.2.2⟩) := by
  obtain ⟨hN1, hs1, hC1, hA1, hA1', aeq, asc⟩ := h1
  obtain ⟨hN2, hs2, hC2, hA2, hA2', beq, bsc⟩ := h2
  have hA := assoc_prod (MonoidHom.fst G₁ G₂) (MonoidHom.snd G₁ G₂) (N₁.prod N₂) N₁ N₂
    (fun k => Iff.rfl) (fun a ha => ⟨(a, 1), Subgroup.mem_prod.mpr ⟨ha, one_mem _⟩, rfl⟩)
    (fun a ha => ⟨(1, a), Subgroup.mem_prod.mpr ⟨one_mem _, ha⟩, rfl⟩) θ₁ θ₂ P₁ P₂ α₁ α₂ hA1 hA2
  have hA' := assoc_prod (pr1 H₁ H₂) (pr2 H₁ H₂) ((N₁.prod N₂).subgroupOf (H₁.prod H₂))
    (N₁.subgroupOf H₁) (N₂.subgroupOf H₂)
    (fun k => Iff.rfl) (fun a ha => ⟨⟨(a.1, 1), Subgroup.mem_prod.mpr ⟨a.2, one_mem _⟩⟩,
      Subgroup.mem_prod.mpr ⟨ha, one_mem _⟩, rfl⟩)
    (fun a ha => ⟨⟨(1, a.1), Subgroup.mem_prod.mpr ⟨one_mem _, a.2⟩⟩,
      Subgroup.mem_prod.mpr ⟨one_mem _, ha⟩, rfl⟩) φ₁ φ₂ P₁' P₂' α₁' α₂' hA1' hA2'
  have hsup : N₁.prod N₂ ⊔ H₁.prod H₂ = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx1 : x.1 ∈ N₁ ⊔ H₁ := by rw [hs1]; exact Subgroup.mem_top _
    have hx2 : x.2 ∈ N₂ ⊔ H₂ := by rw [hs2]; exact Subgroup.mem_top _
    have := hN1; have := hN2
    obtain ⟨n₁, hn₁, k₁, hk₁, e1⟩ := Subgroup.mem_sup_of_normal_left.mp hx1
    obtain ⟨n₂, hn₂, k₂, hk₂, e2⟩ := Subgroup.mem_sup_of_normal_left.mp hx2
    have : x = (n₁, n₂) * (k₁, k₂) := by
      ext
      · exact e1.symm
      · exact e2.symm
    rw [this]
    exact Subgroup.mul_mem_sup (Subgroup.mem_prod.mpr ⟨hn₁, hn₂⟩)
      (Subgroup.mem_prod.mpr ⟨hk₁, hk₂⟩)
  refine ⟨?_, hsup, fun c hc => Subgroup.mem_prod.mpr ⟨hC1 (cent_fst hc), hC2 (cent_snd hc)⟩,
    hA, hA', fun h₁ h₂ => ?_, ?_⟩
  · have := hN1; have := hN2; infer_instance
  · exact congrArg₂ (· * ·) (aeq (pr1 H₁ H₂ h₁) (pr1 H₁ H₂ h₂)) (beq (pr2 H₁ H₂ h₁) (pr2 H₁ H₂ h₂))
  · intro c hc hcH
    obtain ⟨s₁, e1, e1'⟩ := asc c.1 (cent_fst hc) hcH.1
    obtain ⟨s₂, e2, e2'⟩ := bsc c.2 (cent_snd hc) hcH.2
    refine ⟨s₁ * s₂, ?_, ?_⟩
    · show kronMat (P₁ c.1) (P₂ c.2) = _
      rw [e1, e2, kron_eq, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
        smul_smul]
    · show kronMat (P₁' ⟨c.1, hcH.1⟩) (P₂' ⟨c.2, hcH.2⟩) = _
      rw [e1', e2', kron_eq, Matrix.smul_kronecker, Matrix.kronecker_smul,
        Matrix.one_kronecker_one, smul_smul]

lemma gallagher {G ι ι' ιQ : Type*} [Group G]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype ιQ] [DecidableEq ιQ]
    (N H : Subgroup G) (θ : N → ℂ) (φ : N.subgroupOf H → ℂ)
    (P : G → Matrix ι ι ℂ) (α : G → G → ℂ)
    (P' : H → Matrix ι' ι' ℂ) (α' : H → H → ℂ)
    (Q : G → Matrix ιQ ιQ ℂ)
    (hCT : CentralTripleGe N H θ φ P α P' α')
    (hQ : IsProjRep Q (fun x y => (α x y)⁻¹))
    (hQN : ∀ n : N, Q n = 1) :
    IsOrdinaryRep (kronRep P Q) ∧
      IsOrdinaryRep (kronRep P' (fun h : H => Q h.1)) ∧
      (∀ n : N, charOfRep (kronRep P Q) n = (Fintype.card ιQ : ℂ) * θ n) ∧
      (∀ m : N.subgroupOf H,
        charOfRep (kronRep P' (fun h : H => Q h.1)) m = (Fintype.card ιQ : ℂ) * φ m) ∧
      Fintype.card (ι × ιQ) * Fintype.card ι' = Fintype.card (ι' × ιQ) * Fintype.card ι ∧
      (∀ p : ℕ, Nat.Prime p → ¬ p ∣ Fintype.card ι → ¬ p ∣ Fintype.card ι' →
        (¬ p ∣ Fintype.card (ι × ιQ) ↔ ¬ p ∣ Fintype.card (ι' × ιQ))) ∧
      (∀ (c : G), c ∈ Subgroup.centralizer (N : Set G) → ∀ (hcH : c ∈ H) (μ : ℂ),
        Q c = μ • 1 →
        ∃ s : ℂ, kronRep P Q c = (s * μ) • 1 ∧
          kronRep P' (fun h : H => Q h.1) ⟨c, hcH⟩ = (s * μ) • 1) := by
  obtain ⟨hN, hNH, hCH, hA, hA', hαα', hsc⟩ := hCT
  have hQH : IsProjRep (fun h : H => Q h.1) (fun x y => (α' x y)⁻¹) := by
    obtain ⟨q0, qinv, q1, qmul⟩ := hQ
    refine ⟨fun x y => ?_, fun x => qinv x.1, q1, fun x y => ?_⟩
    · dsimp only; rw [← hαα']; exact q0 _ _
    · dsimp only; rw [← hαα']; exact qmul x.1 y.1
  refine ⟨kron_inv hA.1 hQ, kron_inv hA'.1 hQH, fun n => ?_, fun m => ?_, ?_,
    fun p hp h1 h2 => ?_, fun c hc hcH μ hμ => ?_⟩
  · show Matrix.trace (Matrix.kroneckerMap (· * ·) (P n) (Q n)) = _
    rw [Matrix.trace_kronecker, hQN n, Matrix.trace_one, ← tr_eq, hA.2.1 n, mul_comm]
  · have hq : Q (m : H).1 = 1 := hQN ⟨_, m.2⟩
    show Matrix.trace (Matrix.kroneckerMap (· * ·) (P' m) (Q (m : H).1)) = _
    rw [Matrix.trace_kronecker, hq, Matrix.trace_one, ← tr_eq, hA'.2.1 m, mul_comm]
  · simp only [Fintype.card_prod]; ring
  · rw [Fintype.card_prod, Fintype.card_prod, Nat.Prime.dvd_mul hp, Nat.Prime.dvd_mul hp]
    tauto
  · obtain ⟨s, e1, e2⟩ := hsc c hc hcH
    refine ⟨s, ?_, ?_⟩
    · show Matrix.kroneckerMap (· * ·) (P c) (Q c) = _
      rw [e1, hμ, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
        smul_smul]
    · show Matrix.kroneckerMap (· * ·) (P' ⟨c, hcH⟩) (Q c) = _
      rw [e2, hμ, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
        smul_smul]

end OMA.P_arxiv_2204_10300

namespace OMA.P_arxiv_2204_10300

noncomputable def castM {G ι : Type*} (M : G → Matrix ι ι ℤ) : G → Matrix ι ι ℂ :=
  fun g => (M g).map (Int.castRingHom ℂ)

lemma cast_ord {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] (M : G → Matrix ι ι ℤ)
    (h1 : M 1 = 1) (hmul : ∀ x y, M (x * y) = M x * M y) : IsOrdinaryRep (castM M) := by
  have hm : ∀ x y, castM M (x * y) = castM M x * castM M y := by
    intro x y; simp only [castM, hmul, Matrix.map_mul]
  have h1' : castM M 1 = 1 := by
    simp only [castM, h1]; exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨fun _ _ => one_ne_zero, fun x => ⟨castM M x⁻¹, ?_, ?_⟩, h1', fun x y => ?_⟩
  · rw [← hm, mul_inv_cancel, h1']
  · rw [← hm, inv_mul_cancel, h1']
  · rw [one_smul, hm]

lemma cast_proj {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] (M : G → Matrix ι ι ℤ)
    (c : G → G → ℤ) (hc : ∀ x y, c x y * c x y = 1)
    (h1 : M 1 = 1) (hinv : ∀ x, M x * (c x x • M x) = 1 ∧ (c x x • M x) * M x = 1)
    (hmul : ∀ x y, M (x * y) = c x y • (M x * M y)) :
    IsProjRep (castM M) (fun x y => ((c x y : ℤ) : ℂ)) := by
  have hsm : ∀ (a : ℤ) (A : Matrix ι ι ℤ), (a • A).map (Int.castRingHom ℂ) =
      (a : ℂ) • A.map (Int.castRingHom ℂ) := by
    intro a A; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, eq_intCast]
  have h1' : castM M 1 = 1 := by
    simp only [castM, h1]; exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨fun x y => ?_, fun x => ⟨(c x x : ℂ) • castM M x, ?_, ?_⟩, h1', fun x y => ?_⟩
  · intro h
    have := hc x y
    rw [Int.cast_eq_zero.mp h] at this
    simp at this
  · rw [castM, ← hsm, ← Matrix.map_mul, (hinv x).1]; exact Matrix.map_one _ (map_zero _) (map_one _)
  · rw [castM, ← hsm, ← Matrix.map_mul, (hinv x).2]; exact Matrix.map_one _ (map_zero _) (map_one _)
  · simp only [castM, hmul, hsm, Matrix.map_mul]

def pz (x : Multiplicative (ZMod 2 × ZMod 2)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 =>
    if (Multiplicative.toAdd x).1 = 0 then
      if i = j then (if (Multiplicative.toAdd x).2 = 1 ∧ i.val = 1 then -1 else 1) else 0
    else
      if i ≠ j then (if (Multiplicative.toAdd x).2 = 1 ∧ i.val = 0 then -1 else 1) else 0

def pcz (x y : Multiplicative (ZMod 2 × ZMod 2)) : ℤ :=
  if (Multiplicative.toAdd x).2 = 1 ∧ (Multiplicative.toAdd y).1 = 1 then -1 else 1

lemma pauli_eq : pauliRep = castM pz := by
  funext x; ext i j
  simp only [pauliRep, castM, pz, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma pcz_eq : pauliCocycle = fun x y => ((pcz x y : ℤ) : ℂ) := by
  funext x y
  simp only [pauliCocycle, pcz]
  split_ifs <;> simp

lemma pz_proj : IsProjRep pauliRep pauliCocycle := by
  rw [pauli_eq, pcz_eq]
  exact cast_proj pz pcz (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma pz_noncob : ¬ ∃ μ : Multiplicative (ZMod 2 × ZMod 2) → ℂ,
    (∀ x, μ x ≠ 0) ∧ (∀ x y, pauliCocycle x y = μ (x * y) * (μ x * μ y)⁻¹) := by
  rintro ⟨μ, _, h⟩
  have key : pauliCocycle (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)))
      (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) =
      pauliCocycle (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
      (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) := by
    rw [h, h, mul_comm (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))),
      mul_comm (μ (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))))]
  rw [pcz_eq] at key
  have e1 : pcz (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)))
      (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) = -1 := by decide +kernel
  have e2 : pcz (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
      (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) = 1 := by decide +kernel
  simp only [e1, e2] at key
  norm_num at key

lemma pz_sq : IsOrdinaryRep (kronRep pauliRep pauliRep) := by
  have h := kron_proj pz_proj pz_proj
  have e : (fun x y => pauliCocycle x y * pauliCocycle x y) = fun _ _ => (1 : ℂ) := by
    funext x y
    rw [pcz_eq]
    have : pcz x y * pcz x y = 1 := by revert x y; decide +kernel
    dsimp only; exact_mod_cast this
  unfold IsOrdinaryRep
  rw [← e]; exact h

end OMA.P_arxiv_2204_10300

namespace OMA.P_arxiv_2204_10300

noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma ω_sq : ω ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [pow_two]
  apply Complex.ext <;> simp [ω, Complex.mul_re, Complex.mul_im] <;> nlinarith [hs3]

lemma ω_cube : ω ^ 3 = 1 := by
  rw [pow_succ, ω_sq]
  apply Complex.ext <;> simp [ω, Complex.mul_re, Complex.mul_im] <;> nlinarith [hs3]

lemma ω_conj : starRingEnd ℂ ω = ω ^ 2 := by
  rw [ω_sq]; apply Complex.ext <;> simp [ω]

lemma ω_sum : 1 + ω + ω ^ 2 = 0 := by
  rw [ω_sq]; apply Complex.ext <;> simp [ω] <;> norm_num

noncomputable def v (j : ZMod 3) : ℂ := ω ^ j.val

lemma v0 : v 0 = 1 := by simp [v]

lemma vadd (a b : ZMod 3) : v (a + b) = v a * v b := by
  rw [v, v, v, ZMod.val_add, ← pow_eq_pow_mod _ ω_cube, pow_add]

lemma vconj (a : ZMod 3) : starRingEnd ℂ (v a) = v (-a) := by
  have h : ∀ a : ZMod 3, (2 * a.val) % 3 = (-a).val := by decide
  rw [v, v, map_pow, ω_conj, ← pow_mul, pow_eq_pow_mod _ ω_cube, h]

lemma vsum : v 0 + v 1 + v 2 = 0 := by
  have h1 : v 1 = ω := by simp [v, ZMod.val_one]
  have h2 : v 2 = ω ^ 2 := rfl
  rw [v0, h1, h2, ω_sum]

def cnt {G : Type*} [Fintype G] (F : G → ℤ) (E : G → ZMod 3) (j : ZMod 3) : ℤ :=
  ∑ g ∈ Finset.univ.filter (fun g => E g = j), F g

lemma inner_gen {G : Type*} [Fintype G] (f₁ f₂ : G → ℤ) (e₁ e₂ : G → ZMod 3) :
    charInner (fun g => (f₁ g : ℂ) * v (e₁ g)) (fun g => (f₂ g : ℂ) * v (e₂ g)) =
      (Fintype.card G : ℂ)⁻¹ *
        ((cnt (fun g => f₁ g * f₂ g) (fun g => e₁ g - e₂ g) 0 : ℂ) * v 0 +
         (cnt (fun g => f₁ g * f₂ g) (fun g => e₁ g - e₂ g) 1 : ℂ) * v 1 +
         (cnt (fun g => f₁ g * f₂ g) (fun g => e₁ g - e₂ g) 2 : ℂ) * v 2) := by
  unfold charInner
  congr 1
  have hg : ∀ g, (f₁ g : ℂ) * v (e₁ g) * starRingEnd ℂ ((f₂ g : ℂ) * v (e₂ g)) =
      ((f₁ g * f₂ g : ℤ) : ℂ) * v (e₁ g - e₂ g) := by
    intro g
    rw [map_mul, map_intCast, vconj, sub_eq_add_neg, vadd]; push_cast; ring
  rw [Finset.sum_congr rfl (fun g _ => hg g)]
  rw [← Finset.sum_fiberwise Finset.univ (fun g => e₁ g - e₂ g)
    (fun g => ((f₁ g * f₂ g : ℤ) : ℂ) * v (e₁ g - e₂ g))]
  have hj : ∀ j, ∑ g ∈ Finset.univ.filter (fun g => e₁ g - e₂ g = j),
      ((f₁ g * f₂ g : ℤ) : ℂ) * v (e₁ g - e₂ g) =
      (cnt (fun g => f₁ g * f₂ g) (fun g => e₁ g - e₂ g) j : ℂ) * v j := by
    intro j
    rw [cnt, Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g hg
    rw [(Finset.mem_filter.mp hg).2]
  rw [Finset.sum_congr rfl (fun j _ => hj j)]
  exact Fin.sum_univ_three _

lemma inner_one {G : Type*} [Fintype G] [Nonempty G] {f₁ f₂ : G → ℤ} {e₁ e₂ : G → ZMod 3}
    (h0 : cnt (fun g => f₁ g * f₂ g) (fun g => e₁ g - e₂ g) 0 = Fintype.card G)
    (h1 : cnt (fun g => f₁ g * f₂ g) (fun g => e₁ g - e₂ g) 1 = 0)
    (h2 : cnt (fun g => f₁ g * f₂ g) (fun g => e₁ g - e₂ g) 2 = 0) :
    charInner (fun g => (f₁ g : ℂ) * v (e₁ g)) (fun g => (f₂ g : ℂ) * v (e₂ g)) = 1 := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inner_gen, h0, h1, h2, v0]
  simp [hc]

lemma inner_zero {G : Type*} [Fintype G] {f₁ f₂ : G → ℤ} {e₁ e₂ : G → ZMod 3} (c : ℤ)
    (h0 : cnt (fun g => f₁ g * f₂ g) (fun g => e₁ g - e₂ g) 0 = c)
    (h1 : cnt (fun g => f₁ g * f₂ g) (fun g => e₁ g - e₂ g) 1 = c)
    (h2 : cnt (fun g => f₁ g * f₂ g) (fun g => e₁ g - e₂ g) 2 = c) :
    charInner (fun g => (f₁ g : ℂ) * v (e₁ g)) (fun g => (f₂ g : ℂ) * v (e₂ g)) = 0 := by
  rw [inner_gen, h0, h1, h2]
  rw [show (c : ℂ) * v 0 + c * v 1 + c * v 2 = c * (v 0 + v 1 + v 2) by ring, vsum]
  simp

def chZ {G ι : Type*} [Fintype ι] (M : G → Matrix ι ι ℤ) (g : G) : ℤ := ∑ i, M g i i

lemma char_cast {G ι : Type*} [Fintype ι] (M : G → Matrix ι ι ℤ) :
    charOfRep (castM M) = fun g => ((chZ M g : ℤ) : ℂ) * v 0 := by
  funext g
  simp [charOfRep, matTrace, castM, chZ, v0, Matrix.map_apply]

noncomputable def Lk {G : Type*} (e : G → ZMod 3) : G → Matrix (Fin 1) (Fin 1) ℂ :=
  fun g => Matrix.of fun _ _ => v (e g)

lemma char_Lk {G : Type*} (e : G → ZMod 3) :
    charOfRep (Lk e) = fun g => ((1 : ℤ) : ℂ) * v (e g) := by
  funext g
  simp [charOfRep, matTrace, Lk]

lemma Lk_ord {G : Type*} [Group G] (e : G → ZMod 3) (h1 : e 1 = 0)
    (hm : ∀ x y, e (x * y) = e x + e y) : IsOrdinaryRep (Lk e) := by
  refine ⟨fun _ _ => one_ne_zero, fun x => ⟨Matrix.of fun _ _ => v (-e x), ?_, ?_⟩, ?_,
    fun x y => ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Lk, ← vadd, v0]
  · ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Lk, ← vadd, v0]
  · ext i j; fin_cases i; fin_cases j
    simp [Lk, h1, v0]
  · ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Lk, hm, vadd]

def fixSub (n : ℕ) (a : Fin n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | σ a = a}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Equiv.Perm.mul_apply] at *
    rw [hy, hx]
  one_mem' := rfl
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    exact Equiv.Perm.inv_eq_iff_eq.mpr hx.symm

def sgnM (g : Equiv.Perm (Fin 3)) : Matrix (Fin 1) (Fin 1) ℤ :=
  Matrix.of fun _ _ => ((Equiv.Perm.sign g : ℤˣ) : ℤ)

def std3 (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun j i => (if σ (Fin.castSucc i) = Fin.castSucc j then 1 else 0) -
    (if σ 2 = Fin.castSucc j then 1 else 0)

def std4 (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun j i => (if σ (Fin.castSucc i) = Fin.castSucc j then 1 else 0) -
    (if σ 3 = Fin.castSucc j then 1 else 0)

def cc (σ : Equiv.Perm (Fin 4)) : ZMod 3 :=
  if σ * σ = 1 then 0 else
    if (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))⁻¹ * σ *
      ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))⁻¹ * σ) = 1 then 1 else 2

lemma s3_part :
    (∃ (R₁ : Equiv.Perm (Fin 3) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₂ : Equiv.Perm (Fin 3) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₃ : Equiv.Perm (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ),
        IsIrredRep R₁ ∧ IsIrredRep R₂ ∧ IsIrredRep R₃ ∧
        charInner (charOfRep R₁) (charOfRep R₂) = 0 ∧
        charInner (charOfRep R₁) (charOfRep R₃) = 0 ∧
        charInner (charOfRep R₂) (charOfRep R₃) = 0 ∧
        1 ^ 2 + 1 ^ 2 + 2 ^ 2 = Fintype.card (Equiv.Perm (Fin 3))) := by
  refine ⟨castM (fun _ => 1), castM sgnM, castM std3, ⟨cast_ord _ rfl (fun _ _ => by simp), ?_⟩,
    ⟨cast_ord _ (by decide +kernel) (by decide +kernel), ?_⟩,
    ⟨cast_ord _ (by decide +kernel) (by decide +kernel), ?_⟩, ?_, ?_, ?_, by decide +kernel⟩
  all_goals simp only [char_cast]
  · exact inner_one (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_one (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_one (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_zero 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_zero 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_zero 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.P_arxiv_2204_10300

namespace OMA.P_arxiv_2204_10300

lemma s3_sylow : ∃ P₂ : Subgroup (Equiv.Perm (Fin 3)),
    Nat.card P₂ = 2 ∧ Subgroup.normalizer (P₂ : Set (Equiv.Perm (Fin 3))) = P₂ := by
  refine ⟨fixSub 3 2, ?_, ?_⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (fun g => Iff.rfl) :
      fixSub 3 2 ≃ {g : Equiv.Perm (Fin 3) // g 2 = 2}), Nat.card_eq_fintype_card]
    decide +kernel
  · ext g
    rw [Subgroup.mem_normalizer_iff]
    show (∀ h : Equiv.Perm (Fin 3), h 2 = 2 ↔ (g * h * g⁻¹) 2 = 2) ↔ g 2 = 2
    revert g; decide +kernel

lemma a3_part : (alternatingGroup (Fin 3)).Normal ∧
    Nat.card (alternatingGroup (Fin 3)) = 3 ∧
    Subgroup.normalizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) = ⊤ := by
  refine ⟨inferInstance, ?_, Subgroup.normalizer_eq_top (alternatingGroup (Fin 3))⟩
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma a4_part : ∃ (R₁ : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₂ : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₃ : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₄ : alternatingGroup (Fin 4) → Matrix (Fin 3) (Fin 3) ℂ),
        IsIrredRep R₁ ∧ IsIrredRep R₂ ∧ IsIrredRep R₃ ∧ IsIrredRep R₄ ∧
        charInner (charOfRep R₁) (charOfRep R₂) = 0 ∧
        charInner (charOfRep R₁) (charOfRep R₃) = 0 ∧
        charInner (charOfRep R₁) (charOfRep R₄) = 0 ∧
        charInner (charOfRep R₂) (charOfRep R₃) = 0 ∧
        charInner (charOfRep R₂) (charOfRep R₄) = 0 ∧
        charInner (charOfRep R₃) (charOfRep R₄) = 0 ∧
        1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 3 ^ 2 = Fintype.card (alternatingGroup (Fin 4)) := by
  refine ⟨Lk (fun _ => 0), Lk (fun g => cc g.1), Lk (fun g => 2 * cc g.1),
    castM (fun g => std4 g.1),
    ⟨Lk_ord _ rfl (fun _ _ => by simp), ?_⟩,
    ⟨Lk_ord _ (by decide +kernel) (by decide +kernel), ?_⟩,
    ⟨Lk_ord _ (by decide +kernel) (by decide +kernel), ?_⟩,
    ⟨cast_ord _ (by decide +kernel) (by decide +kernel), ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, by decide +kernel⟩
  all_goals simp only [char_cast, char_Lk]
  · exact inner_one (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_one (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_one (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_one (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_zero 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_zero 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_zero 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_zero 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_zero 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact inner_zero 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma a4_sylow : ∃ P₃ : Subgroup (alternatingGroup (Fin 4)),
    Nat.card P₃ = 3 ∧ Subgroup.normalizer (P₃ : Set (alternatingGroup (Fin 4))) = P₃ := by
  refine ⟨(fixSub 4 3).comap (alternatingGroup (Fin 4)).subtype, ?_, ?_⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (fun g => Iff.rfl) :
      (fixSub 4 3).comap (alternatingGroup (Fin 4)).subtype ≃
        {g : alternatingGroup (Fin 4) // g.1 3 = 3}), Nat.card_eq_fintype_card]
    decide +kernel
  · ext g
    rw [Subgroup.mem_normalizer_iff]
    show (∀ h : alternatingGroup (Fin 4), h.1 3 = 3 ↔ (g * h * g⁻¹).1 3 = 3) ↔ g.1 3 = 3
    revert g; decide +kernel

lemma const_assoc {G : Type*} [Group G] (N : Subgroup G) :
    IsAssociatedProjRep N (fun _ => 1) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ _ => 1) := by
  refine ⟨⟨fun _ _ => one_ne_zero, fun _ => ⟨1, by simp, by simp⟩, rfl, fun _ _ => by simp⟩,
    fun _ => by simp [matTrace], fun _ _ => by simp, fun _ _ _ _ => rfl,
    fun _ _ => ⟨1, by simp⟩⟩

lemma s4_part : let H : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers (Equiv.swap 0 1);
       H ≠ ⊤ ∧
       Subgroup.centralizer (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) = ⊥ ∧
       CentralTripleGe (alternatingGroup (Fin 4)) H
         (fun _ => 1) (fun _ => 1)
         (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ _ => 1)
         (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ _ => 1) := by
  intro H
  have hsw : Equiv.swap (0 : Fin 4) 1 ∈ H := Subgroup.mem_zpowers _
  have hcent : Subgroup.centralizer (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) = ⊥ := by
    ext c
    rw [Subgroup.mem_centralizer_iff, Subgroup.mem_bot]
    simp only [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
    revert c; decide +kernel
  refine ⟨?_, hcent, inferInstance, ?_, ?_, const_assoc _, const_assoc _, fun _ _ => rfl,
    fun _ _ _ => ⟨1, by simp, by simp⟩⟩
  · intro hH
    have hle : H ≤ fixSub 4 2 := Subgroup.zpowers_le.mpr (show (Equiv.swap (0 : Fin 4) 1) 2 = 2 by
      decide)
    rw [hH] at hle
    have h12 := hle (Subgroup.mem_top (Equiv.swap (1 : Fin 4) 2))
    have h12' : (Equiv.swap (1 : Fin 4) 2) 2 = 2 := h12
    exact absurd h12' (by decide)
  · rw [eq_top_iff]
    have hall : ∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 ∨
        Equiv.Perm.sign (g * Equiv.swap 0 1) = 1 := by decide +kernel
    intro g _
    have hg : g ∈ alternatingGroup (Fin 4) ∨ g * Equiv.swap 0 1 ∈ alternatingGroup (Fin 4) := by
      simp only [Equiv.Perm.mem_alternatingGroup]
      exact hall g
    rcases hg with hg | hg
    · exact Subgroup.mem_sup_left hg
    · have := Subgroup.mul_mem_sup hg (H.inv_mem hsw)
      simpa using this
  · rw [hcent]; exact bot_le

end OMA.P_arxiv_2204_10300

open OMA.P_arxiv_2204_10300

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_10300.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨pz_proj, pz_noncob, pz_sq⟩,
    ⟨s3_part, s3_sylow, a3_part⟩, ⟨a4_part, a4_sylow, s4_part⟩⟩
  · intro G ι₁ ι₂ _ _ _ _ _ _ P α Q β hP
    refine ⟨fun x => proj_unit hP x, fun x y z => proj_cocycle hP x y z,
      fun hQ => ⟨kron_proj hP hQ, fun g => ?_⟩, fun hQ => kron_inv hP hQ,
      fun μ h1 h0 => gauge hP μ h1 h0⟩
    exact Matrix.trace_kronecker (P g) (Q g)
  · intro G ι _ _ _ N θ P α hN hA
    exact refl_ge N θ P α hN hA
  · intro G ι₁ ι₂ ι₃ _ _ _ _ _ _ _ _ _ _ N H K θ φ ψ P α P' α' P'' α'' hKH h1 h2
    exact trans_ge N H K θ φ ψ P α P' α' P'' α'' hKH h1 h2
  · intro G _ N H _ hNH
    exact ⟨fun J hJ => dedek N H hNH J hJ, iso_part N H hNH⟩
  · intro G ι ι' ιQ _ _ _ _ _ _ _ N H θ φ P α P' α' Q hCT hQ hQN
    exact gallagher N H θ φ P α P' α' Q hCT hQ hQN
  · intro G₁ G₂ ι₁ ι₁' ι₂ ι₂' _ _ _ _ _ _ _ _ _ _ N₁ H₁ N₂ H₂ θ₁ φ₁ θ₂ φ₂ P₁ α₁ P₁' α₁'
      P₂ α₂ P₂' α₂' h1 h2
    exact prod_ge N₁ H₁ N₂ H₂ θ₁ φ₁ θ₂ φ₂ P₁ α₁ P₁' α₁' P₂ α₂ P₂' α₂' h1 h2
  · intro G _ _ N _ p _ P
    rw [sup_comm]; exact Sylow.normalizer_sup_eq_top P
  · intro G _ p P hP
    exact Subgroup.normalizer_eq_top_iff.mpr hP
