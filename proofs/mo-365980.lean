import OMAStatements.S_mo_365980

open OMA.S_mo_365980

theorem OMA.solution : type_of% @OMA.S_mo_365980.main := by
  intro N E G _ _ _ i p hi hp hex
  -- For each e : E and n : N, e * i n * e⁻¹ lies in p.ker = i.range
  have hconj_mem : ∀ (e : E) (n : N), e * i n * e⁻¹ ∈ i.range := by
    intro e n
    rw [hex, MonoidHom.mem_ker, map_mul, map_mul, map_inv]
    have hpn : p (i n) = 1 := by
      have : i n ∈ p.ker := by rw [← hex]; exact ⟨n, rfl⟩
      exact this
    simp [hpn]
  -- Define conjugation on N induced by e : E
  let conjN : E → N → N := fun e n => Classical.choose (hconj_mem e n)
  have hconjN_spec : ∀ (e : E) (n : N), i (conjN e n) = e * i n * e⁻¹ :=
    fun e n => Classical.choose_spec (hconj_mem e n)
  have hconjN_mul : ∀ (e : E) (n₁ n₂ : N), conjN e (n₁ * n₂) = conjN e n₁ * conjN e n₂ := by
    intro e n₁ n₂
    apply hi
    rw [map_mul, hconjN_spec, hconjN_spec, hconjN_spec, map_mul]
    group
  let conjHom : E → (N →* N) := fun e =>
    { toFun := conjN e
      map_one' := by
        apply hi
        rw [hconjN_spec, map_one, mul_one, mul_inv_cancel]
      map_mul' := hconjN_mul e }
  have hconjHom_comp : ∀ (e₁ e₂ : E) (n : N), conjHom (e₁ * e₂) n = conjHom e₁ (conjHom e₂ n) := by
    intro e₁ e₂ n
    apply hi
    change i (conjN (e₁ * e₂) n) = i (conjN e₁ (conjN e₂ n))
    rw [hconjN_spec, hconjN_spec, hconjN_spec]
    group
  have hconjHom_one : ∀ (n : N), conjHom 1 n = n := by
    intro n
    apply hi
    change i (conjN 1 n) = i n
    rw [hconjN_spec]
    group
  -- Lift conjHom e to Abelianization N →* Abelianization N
  let conjAb : E → (Abelianization N →* Abelianization N) :=
    fun e => Abelianization.map (conjHom e)
  have hconjAb_mul : ∀ (e₁ e₂ : E), conjAb (e₁ * e₂) = (conjAb e₁).comp (conjAb e₂) := by
    intro e₁ e₂
    apply Abelianization.hom_ext
    ext n
    simp only [conjAb, MonoidHom.comp_apply, Abelianization.map_of]
    congr 1
    exact hconjHom_comp e₁ e₂ n
  have hconjAb_one : conjAb 1 = MonoidHom.id (Abelianization N) := by
    apply Abelianization.hom_ext
    ext n
    simp only [conjAb, MonoidHom.comp_apply, Abelianization.map_of, MonoidHom.id_apply]
    congr 1
    exact hconjHom_one n
  -- Build E →* MulAut (Abelianization N)
  let actE : E →* MulAut (Abelianization N) :=
    { toFun := fun e =>
        { toFun := conjAb e
          invFun := conjAb e⁻¹
          left_inv := fun x => by
            have h := congr_arg (fun f => f x) (hconjAb_mul e⁻¹ e)
            rw [inv_mul_cancel, hconjAb_one] at h
            exact h.symm
          right_inv := fun x => by
            have h := congr_arg (fun f => f x) (hconjAb_mul e e⁻¹)
            rw [mul_inv_cancel, hconjAb_one] at h
            exact h.symm
          map_mul' := (conjAb e).map_mul }
      map_one' := by
        ext x
        exact congr_arg (fun f => f x) hconjAb_one
      map_mul' := fun e₁ e₂ => by
        ext x
        exact congr_arg (fun f => f x) (hconjAb_mul e₁ e₂) }
  -- Inner automorphisms of N act trivially on Abelianization N
  have hactE_ker : ∀ e : E, p e = 1 → actE e = 1 := by
    intro e he
    have hmem : e ∈ i.range := by rw [hex]; exact he
    rcases hmem with ⟨m, rfl⟩
    apply MulEquiv.toMonoidHom_injective
    apply Abelianization.hom_ext
    ext n
    change Abelianization.of (conjN (i m) n) = Abelianization.of n
    have hmn : conjN (i m) n = m * n * m⁻¹ := by
      apply hi
      rw [hconjN_spec, map_mul, map_mul, map_inv]
    rw [hmn, map_mul, map_mul, map_inv]
    rw [mul_comm (Abelianization.of m) (Abelianization.of n), mul_assoc,
      mul_inv_cancel, mul_one]
  -- Descend actE along p : E →* G
  let liftG : G → MulAut (Abelianization N) := fun g => actE (Classical.choose (hp g))
  have hliftG_eq : ∀ e : E, liftG (p e) = actE e := by
    intro e
    dsimp only [liftG]
    set e' := Classical.choose (hp (p e))
    have he' : p e' = p e := Classical.choose_spec (hp (p e))
    have hker : p (e' * e⁻¹) = 1 := by
      rw [map_mul, map_inv, he', mul_inv_cancel]
    have h1 : actE (e' * e⁻¹) = 1 := hactE_ker (e' * e⁻¹) hker
    rw [map_mul, map_inv] at h1
    exact eq_of_mul_inv_eq_one h1
  let ρ : G →* MulAut (Abelianization N) :=
    { toFun := liftG
      map_one' := by
        rw [← map_one p, hliftG_eq, map_one]
      map_mul' := fun g₁ g₂ => by
        rcases hp g₁ with ⟨e₁, rfl⟩
        rcases hp g₂ with ⟨e₂, rfl⟩
        rw [← map_mul, hliftG_eq, hliftG_eq, hliftG_eq, map_mul] }
  refine ⟨ρ, ?_, ?_⟩
  · intro e n n' hn'
    change liftG (p e) (Abelianization.of n) = Abelianization.of n'
    rw [hliftG_eq]
    change Abelianization.of (conjN e n) = Abelianization.of n'
    congr 1
    apply hi
    rw [hconjN_spec, hn']
  · intro ρ' hρ'
    apply MonoidHom.ext
    intro g
    rcases hp g with ⟨e, rfl⟩
    apply MulEquiv.toMonoidHom_injective
    apply Abelianization.hom_ext
    ext n
    change ρ' (p e) (Abelianization.of n) = ρ (p e) (Abelianization.of n)
    have h1 := hρ' e n (conjN e n) (hconjN_spec e n)
    have h2 : ρ (p e) (Abelianization.of n) = Abelianization.of (conjN e n) := by
      change liftG (p e) (Abelianization.of n) = Abelianization.of (conjN e n)
      rw [hliftG_eq]
      rfl
    rw [h1, h2]
