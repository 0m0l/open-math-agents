import OMAStatements.S_mo_57046
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w5E
open OMA.S_mo_57046

def toLin {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M]
    [Module R N] (f : M → N) (hf : IsRLinear R f) : M →ₗ[R] N :=
  { toFun := f, map_add' := hf.1, map_smul' := hf.2 }

theorem toLin_apply {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M]
    [Module R N] (f : M → N) (hf : IsRLinear R f) (x : M) : toLin f hf x = f x := rfl

theorem proj_of {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
    (h : IsProjectiveMod R P) : Module.Projective R P := by
  obtain ⟨s, hs, hsp⟩ := h (P →₀ R) P (Finsupp.linearCombination R id) id
    ⟨fun x y => map_add _ x y, fun r x => map_smul _ r x⟩
    (fun y => ⟨Finsupp.single y 1, by simp⟩) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨⟨toLin s hs, hsp⟩⟩

theorem isproj_of {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
    [Module.Projective R P] : IsProjectiveMod R P := by
  intro M N _ _ _ _ π f hπ hsurj hf
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (toLin π hπ) (toLin f hf) hsurj
  exact ⟨h, ⟨fun x y => map_add h x y, fun r x => map_smul h r x⟩,
    fun p => LinearMap.congr_fun hh p⟩

def SF (R P : Type) [CommRing R] [AddCommGroup P] [Module R P] : Prop :=
  ∃ a b : ℕ, Nonempty ((P × (Fin a → R)) ≃ₗ[R] (Fin b → R))

theorem sf_to {R P : Type} [CommRing R] [AddCommGroup P] [Module R P] (h : SF R P) :
    IsStablyFree R P := by
  obtain ⟨a, b, ⟨e⟩⟩ := h
  refine ⟨a, b, fun p v => e (p, v), fun w => (e.symm w).1, fun w => (e.symm w).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p1 p2 v1 v2; rw [← map_add]; rfl
  · intro r p v; rw [← map_smul]; rfl
  · intro w1 w2; simp
  · intro r w; simp
  · intro p v; simp
  · intro w; simp

theorem sf_from {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
    (h : IsStablyFree R P) : SF R P := by
  obtain ⟨m, n, f, gP, gF, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨m, n, ⟨⟨⟨⟨fun x => f x.1 x.2, ?_⟩, ?_⟩, fun w => (gP w, gF w), ?_, ?_⟩⟩⟩
  · intro x y; exact h1 _ _ _ _
  · intro r x; exact h2 _ _ _
  · intro x; exact Prod.ext (h5 x.1 x.2).1 (h5 x.1 x.2).2
  · intro w; exact h6 w

theorem sf_free {R P : Type} [CommRing R] [AddCommGroup P] [Module R P] (n : ℕ)
    (e : P ≃ₗ[R] (Fin n → R)) : SF R P :=
  ⟨0, n, ⟨(LinearEquiv.prodUnique).trans e⟩⟩

theorem kernel_res {R P : Type} [CommRing R] [AddCommGroup P] [Module R P] (r : ℕ)
    (m : Fin (r + 2) → ℕ) (d0 : (Fin (m 0) → R) →ₗ[R] P)
    (ds : (i : Fin (r + 1)) → (Fin (m i.succ) → R) → (Fin (m i.castSucc) → R))
    (hds : ∀ i, IsRLinear R (ds i))
    (hex0 : ∀ x, d0 x = 0 ↔ ∃ y, ds 0 y = x)
    (hex : ∀ (i : Fin r) (x : Fin (m i.castSucc.succ) → R),
          ds i.castSucc x = 0 ↔ ∃ y, ds i.succ y = x)
    (hinj : ∀ x, ds (Fin.last r) x = 0 → x = 0) :
    HasFreeResolution R (LinearMap.ker d0) (r + 1) (fun i => m i.succ) := by
  have mem : ∀ y, ds 0 y ∈ LinearMap.ker d0 := fun y => (hex0 (ds 0 y)).2 ⟨y, rfl⟩
  have lin0 : IsRLinear R (fun y => (⟨ds 0 y, mem y⟩ : LinearMap.ker d0)) :=
    ⟨fun x y => Subtype.ext ((hds 0).1 x y), fun c x => Subtype.ext ((hds 0).2 c x)⟩
  have surj0 : ∀ p : LinearMap.ker d0, ∃ x, (⟨ds 0 x, mem x⟩ : LinearMap.ker d0) = p := by
    intro p
    obtain ⟨y, hy⟩ := (hex0 p.1).1 p.2
    exact ⟨y, Subtype.ext hy⟩
  cases r with
  | zero =>
    refine ⟨fun y => ⟨ds 0 y, mem y⟩, lin0, surj0, fun x hx => ?_⟩
    exact hinj x (congrArg Subtype.val hx)
  | succ r =>
    refine ⟨fun y => ⟨ds 0 y, mem y⟩, fun i => ds i.succ, lin0, fun i => hds i.succ, surj0,
      ?_, ?_, ?_⟩
    · intro x
      have := hex 0 x
      constructor
      · intro hx; exact this.1 (congrArg Subtype.val hx)
      · intro hx; exact Subtype.ext (this.2 hx)
    · intro i x
      exact hex i.succ x
    · exact hinj

theorem schanuel (R : Type) [CommRing R] : ∀ (r : ℕ) (P : Type) [AddCommGroup P] [Module R P]
    (m : Fin r → ℕ), Module.Projective R P → HasFreeResolution R P r m → SF R P := by
  intro r
  induction r with
  | zero =>
    intro P _ _ m _ h
    have h' : ∀ p : P, p = 0 := h
    haveI : Subsingleton P := ⟨fun a b => by rw [h' a, h' b]⟩
    exact ⟨0, 0, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  | succ r ih =>
    intro P _ _ m hP h
    cases r with
    | zero =>
      obtain ⟨d0, hl, hs, hi⟩ := h
      have hinj : Function.Injective (toLin d0 hl) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        exact hi
      exact sf_free _ (LinearEquiv.ofBijective (toLin d0 hl) ⟨hinj, hs⟩).symm
    | succ r =>
      obtain ⟨d0, ds, hd0, hds, hsurj, hex0, hex, hinj⟩ := h
      set d0L := toLin d0 hd0
      obtain ⟨s, hs⟩ := Module.projective_lifting_property d0L LinearMap.id hsurj
      have hs' : ∀ p, d0L (s p) = p := fun p => LinearMap.congr_fun hs p
      set K := LinearMap.ker d0L
      set T : (Fin (m 0) → R) →ₗ[R] (Fin (m 0) → R) := LinearMap.id - s ∘ₗ d0L with hT
      have memK : ∀ x, T x ∈ K := by
        intro x
        show d0L (T x) = 0
        simp only [T, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
        rw [map_sub, hs', sub_self]
      set ρ : (Fin (m 0) → R) →ₗ[R] K := T.codRestrict K memK
      have hρ : ρ ∘ₗ K.subtype = LinearMap.id := by
        ext ⟨k, hk⟩ : 1
        apply Subtype.ext
        simp only [ρ, T, LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply,
          LinearMap.sub_apply, LinearMap.id_apply]
        rw [LinearMap.mem_ker.mp hk, map_zero, sub_zero]
      haveI : Module.Projective R K := Module.Projective.of_split K.subtype ρ hρ
      have E0 : (Fin (m 0) → R) ≃ₗ[R] (P × K) := by
        refine LinearEquiv.ofLinear (d0L.prod ρ) (s.coprod K.subtype)
          (LinearMap.ext fun pk => ?_) (LinearMap.ext fun x => ?_)
        · obtain ⟨p, k⟩ := pk
          have hk : d0L (k : Fin (m 0) → R) = 0 := k.2
          show (d0L (s p + k), ρ (s p + k)) = (p, k)
          have e1 : d0L (s p + k) = p := by rw [map_add, hs', hk, add_zero]
          refine Prod.ext e1 (Subtype.ext ?_)
          show T (s p + k) = k
          simp only [T, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, e1]
          abel
        · show s (d0L x) + T x = x
          simp only [T, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
          abel
      have hK := kernel_res r m d0L ds hds hex0 hex hinj
      obtain ⟨a, b, ⟨eK⟩⟩ := ih K (fun i => m i.succ) inferInstance hK
      refine ⟨b, m 0 + a, ⟨?_⟩⟩
      exact ((((LinearEquiv.refl R P).prodCongr eK.symm).trans
        (LinearEquiv.prodAssoc R P K (Fin a → R)).symm).trans
        ((E0.symm.prodCongr (LinearEquiv.refl R (Fin a → R))).trans
          (LinearEquiv.sumArrowLequivProdArrow (Fin (m 0)) (Fin a) R R).symm)).trans
        (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)

theorem ringhom_nat {B k : Type} [CommRing B] [Field k] {φ : B → k} (h : IsRingHom φ)
    (n : ℕ) : φ (n : B) = (n : k) := by
  have h0 : φ 0 = 0 := by
    have := h.2.1 0 0
    rw [add_zero] at this
    simpa using this
  induction n with
  | zero => simpa using h0
  | succ n ih => push_cast; rw [h.2.1, ih, h.1]

theorem part4 (B k P : Type) [CommRing B] [Field k] [AddCommGroup P] [Module B P]
    (e : B) (φ₁ φ₂ : B → k) (ι : P → B) (π : B → P)
    (h1 : IsRingHom φ₁) (h2 : IsRingHom φ₂) (he1 : φ₁ e = 1) (he2 : φ₂ e = 0)
    (hι : IsRLinear B ι) (hπ : IsRLinear B π)
    (hπι : ∀ p, π (ι p) = p) (hιπ : ∀ b, ι (π b) = e * b) :
    IsProjectiveMod B P ∧ ¬ IsStablyFree B P ∧
      ∀ (r : ℕ) (m : Fin r → ℕ), ¬ HasFreeResolution B P r m := by
  set ιL := toLin ι hι
  set πL := toLin π hπ
  have hsplit : πL ∘ₗ ιL = LinearMap.id := LinearMap.ext fun p => hπι p
  haveI hP : Module.Projective B P := Module.Projective.of_split ιL πL hsplit
  haveI : Nontrivial B := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have a := h1.1
    rw [← h] at a
    have h0 : φ₁ 0 = 0 := by
      have := h1.2.1 0 0
      rw [add_zero] at this
      simpa using this
    rw [h0] at a
    exact zero_ne_one a
  have notSF : ¬ SF B P := by
    rintro ⟨a, b, ⟨E⟩⟩
    let Φ : (B × (Fin a → B)) →ₗ[B] (Fin b → B) :=
      E.toLinearMap ∘ₗ (πL.prodMap LinearMap.id)
    let Ψ : (Fin b → B) →ₗ[B] (B × (Fin a → B)) :=
      (ιL.prodMap LinearMap.id) ∘ₗ E.symm.toLinearMap
    have hΦΨ : Φ ∘ₗ Ψ = LinearMap.id := by
      refine LinearMap.ext fun w => ?_
      simp only [Φ, Ψ, LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
        LinearEquiv.coe_coe]
      have : πL (ιL (E.symm w).1) = (E.symm w).1 := hπι _
      rw [this]
      simp
    have hΨΦ : Ψ ∘ₗ Φ = (e • (LinearMap.id : B →ₗ[B] B)).prodMap LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      simp only [Φ, Ψ, LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.smul_apply, smul_eq_mul]
      have : ιL (πL x.1) = e * x.1 := hιπ _
      rw [this]
    have ht := LinearMap.trace_comp_comm' Φ Ψ
    rw [hΦΨ, hΨΦ, LinearMap.trace_prodMap', map_smul, LinearMap.trace_id, LinearMap.trace_id,
      LinearMap.trace_id, Module.finrank_fin_fun, Module.finrank_self,
      Module.finrank_fin_fun] at ht
    simp only [smul_eq_mul, Nat.cast_one, mul_one] at ht
    have g1 := congrArg φ₁ ht
    have g2 := congrArg φ₂ ht
    rw [h1.2.1, ringhom_nat h1, ringhom_nat h1, he1] at g1
    rw [h2.2.1, ringhom_nat h2, ringhom_nat h2, he2] at g2
    have : (1 : k) = 0 := by
      linear_combination g1 - g2
    exact one_ne_zero this
  refine ⟨isproj_of, fun h => notSF (sf_from h), fun r m h => notSF (schanuel B r P m hP h)⟩

theorem part2 (k : Type) [Field k] (hk : ∀ n : ℕ, 1 ≤ n → (n : k) ≠ 0) :
      (∀ n (a : k), ktDiff n (ktDiff (n + 1) a) = 0) ∧
      (∀ n (a : k), 1 ≤ n →
        ktDiff (n + 1) (ktHomotopy n a) + ktHomotopy (n - 1) (ktDiff n a) = a) ∧
      (∀ a : k, ktDiff 0 a = 0 ∧ ∀ b : k, ktDiff 1 b = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a
    unfold ktDiff
    by_cases h : n % 2 = 0
    · have h' : ¬ (n + 1) % 2 = 0 := by omega
      rw [if_neg h', if_pos h, mul_zero]
    · rw [if_neg h]
  · intro n a hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h1 : ¬ n % 2 = 1 := by omega
      have h2 : ¬ (n + 1) % 2 = 0 := by omega
      have h3 : (n - 1) % 2 = 1 := by omega
      have h4 : (n - 1) / 2 + 1 = n / 2 := by omega
      unfold ktDiff ktHomotopy
      rw [if_neg h1, if_neg h2, if_pos h, if_pos h3, h4, zero_add, ← mul_assoc,
        inv_mul_cancel₀ (hk _ (by omega)), one_mul]
    · have h1 : ¬ n % 2 = 0 := by omega
      have h2 : (n + 1) % 2 = 0 := by omega
      have h4 : (n + 1) / 2 = n / 2 + 1 := by omega
      unfold ktDiff ktHomotopy
      rw [if_pos h, if_pos h2, if_neg h1, h4, ← mul_assoc,
        mul_inv_cancel₀ (hk _ (by omega)), one_mul]
      split_ifs <;> simp
  · intro a
    refine ⟨?_, fun b => ?_⟩
    · unfold ktDiff; simp
    · unfold ktDiff; simp

theorem part1 (A : Type) [CommRing A] (f₁ f₂ : A) (h1 : ∀ a, f₁ * a = 0 → a = 0)
    (h2 : ∀ a b, f₁ * a + f₂ * b = 0 → ∃ c, b = f₁ * c) :
    (∀ c, -f₂ * c = 0 ∧ f₁ * c = 0 → c = 0) ∧
      (∀ a b, f₁ * a + f₂ * b = 0 ↔ ∃ c, a = -f₂ * c ∧ b = f₁ * c) := by
  refine ⟨fun c hc => h1 c hc.2, fun a b => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := h2 a b h
    refine ⟨c, ?_, rfl⟩
    have : f₁ * (a + f₂ * c) = 0 := by rw [← h]; ring
    have := h1 _ this
    linear_combination this
  · rintro ⟨c, rfl, rfl⟩; ring

theorem sol : type_of% @OMA.S_mo_57046.main := by
  refine ⟨fun A _ f₁ f₂ => part1 A f₁ f₂, fun k _ => part2 k, ?_, ?_⟩
  · intro R P _ _ _ hP r m h
    exact sf_to (schanuel R r P m (proj_of hP) h)
  · intro B k P _ _ _ _ e φ₁ φ₂ ι π h1 h2 he1 he2 hι hπ hπι hιπ
    exact part4 B k P e φ₁ φ₂ ι π h1 h2 he1 he2 hι hπ hπι hιπ

end OMA.X210w5E

theorem OMA.solution : type_of% @OMA.S_mo_57046.main := OMA.X210w5E.sol
