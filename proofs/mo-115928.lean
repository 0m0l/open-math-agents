import OMAStatements.S_mo_115928

open OMA.S_mo_115928

namespace OMA.P_mo_115928

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem root_pow {n : ℕ} (z : roots (K := K) n) : (z : Kˣ)^n = 1 := z.property

theorem norm_base (p : ℕ) (hp : Module.finrank k K = p) (u : Kˣ)
    (h : ∃ y : k, algebraMap k K y = u) : liftedNorm k K u = u^p := by
  obtain ⟨y,hy⟩ := h
  apply Units.ext
  change algebraMap k K (Algebra.norm k (u : K)) = (u : K)^p
  rw [← hy, Algebra.norm_algebraMap, hp, map_pow]

theorem diff_val (σ : K ≃ₐ[k] K) (u : Kˣ) :
    (difference σ u : K) = (u : K) / σ (u : K) := by
  change ((u / Units.map σ.toRingEquiv.toRingHom.toMonoidHom u : Kˣ) : K) = _
  rw [Units.val_div_eq_div_val]
  rfl

theorem diff_base (σ : K ≃ₐ[k] K) (u : Kˣ)
    (h : ∃ y : k, algebraMap k K y = u) : difference σ u = 1 := by
  obtain ⟨y,hy⟩ := h
  apply Units.ext
  rw [diff_val, ← hy, σ.commutes]
  exact div_self (by rw [hy]; exact u.ne_zero)

theorem norm_diff (σ : K ≃ₐ[k] K) (u : Kˣ) :
    liftedNorm k K (difference σ u) = 1 := by
  change liftedNorm k K (u / Units.map σ.toRingEquiv.toRingHom.toMonoidHom u) = 1
  rw [map_div, div_eq_one]
  apply Units.ext
  change algebraMap k K (Algebra.norm k (u : K)) =
    algebraMap k K (Algebra.norm k (σ (u : K)))
  rw [Algebra.norm_eq_of_algEquiv]

theorem pow_pred (p r : ℕ) (hr : 0 < r) : p^(r-1)*p = p^r := by
  rw [← pow_succ, Nat.sub_add_cancel hr]

theorem root_mono {u : Kˣ} {p r t : ℕ} (hr : r ≤ t)
    (hu : u^(p^r) = 1) : u^(p^t) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hu).trans (Nat.pow_dvd_pow p hr))

theorem framework : Framework := by
  classical
  intro k K _ _ _ _ _ _ σ hσ p r t hp hd hr ht hbase hmax
  let N := liftedNorm k K
  let d := difference σ
  let C := cycles k K p r t
  let B : Subgroup C := (boundary σ p r t).comap C.subtype
  let Q := C ⧸ B
  let D := C.comap (productPower (K := K) p r t)
  let F : D →* C := ((productPower (K := K) p r t).comp D.subtype).codRestrict C
    (fun x => x.property)
  let J : D →* Q := (QuotientGroup.mk' B).comp F
  have hF : Function.Surjective F := by
    intro y
    obtain ⟨x,hx⟩ := y.property.1
    exact ⟨⟨x, by change productPower p r t x ∈ C; rw [hx]; exact y.property⟩, Subtype.ext hx⟩
  have hJ : Function.Surjective J := (QuotientGroup.mk'_surjective B).comp hF
  have hnorm (a : Kˣ) (z : roots (K := K) (p^r))
      (h : a^(p^t)*(z : Kˣ) ∈ C) : (N a)^(p^t)*(z : Kˣ)^p = 1 := by
    have h' : N (a^(p^t)*(z : Kˣ)) = 1 := h.2
    rwa [map_mul, map_pow, norm_base p hd _ (hbase _ (root_pow z))] at h'
  have hnr (a : Kˣ) (z : roots (K := K) (p^r))
      (h : a^(p^t)*(z : Kˣ) ∈ C) : (N a)^(p^r) = 1 := by
    apply hmax _ (t+r)
    have h' := congrArg (fun u : Kˣ => u^(p^r)) (hnorm a z h)
    have hz : ((z : Kˣ)^p)^(p^r) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, root_pow z, one_pow]
    rw [mul_pow, hz, mul_one, ← pow_mul, ← pow_add, one_pow] at h'
    exact h'
  let HN : D →* roots (K := K) p := {
    toFun := fun x => ⟨(N x.val.1)^(p^(r-1)), by
      change ((N x.val.1)^(p^(r-1)))^p = 1
      rw [← pow_mul, pow_pred p r hr]
      exact hnr _ _ x.property⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := by intro x y; apply Subtype.ext; change (N (x.val.1*y.val.1))^(p^(r-1)) = _; simp [mul_pow] }
  let HM : D →* roots (K := K) p := {
    toFun := fun x => ⟨(x.val.2 : Kˣ)*(N x.val.1)^(p^(t-1)), by
      change ((x.val.2 : Kˣ)*(N x.val.1)^(p^(t-1)))^p = 1
      rw [mul_pow, ← pow_mul, pow_pred p t ht, mul_comm]
      exact hnorm _ _ x.property⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := by
      intro x y; apply Subtype.ext
      change ((x.val.2 : Kˣ)*(y.val.2 : Kˣ))*(N (x.val.1*y.val.1))^(p^(t-1)) = _
      rw [map_mul, mul_pow]
      change _ = ((x.val.2 : Kˣ)*(N x.val.1)^(p^(t-1)))*((y.val.2 : Kˣ)*(N y.val.1)^(p^(t-1)))
      ac_rfl }
  have hker (x : D) (hx : x ∈ J.ker) :
      ∃ b : Kˣ, b^(p^r) = 1 ∧ N x.val.1 = b^p ∧
        b^(p^t)*(x.val.2 : Kˣ) = 1 := by
    have hB : F x ∈ B := (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨v,hv,he⟩ := Subgroup.mem_map.mp (show (F x : Kˣ) ∈ boundary σ p r t from hB)
    obtain ⟨⟨c,w⟩,hc⟩ := hv
    change c^(p^t)*(w : Kˣ) = v at hc
    change d v = x.val.1^(p^t)*(x.val.2 : Kˣ) at he
    rw [← hc, map_mul, map_pow, diff_base σ _ (hbase _ (root_pow w)), mul_one] at he
    let b := x.val.1 / d c
    have hb : b^(p^t)*(x.val.2 : Kˣ) = 1 := by
      dsimp [b]
      rw [div_pow, div_mul_eq_mul_div, ← he, div_self']
    have hb' : b^(p^r) = 1 := by
      apply hmax _ (t+r)
      have hh := congrArg (fun u : Kˣ => u^(p^r)) hb
      rw [mul_pow, root_pow, mul_one, one_pow, ← pow_mul, ← pow_add] at hh
      exact hh
    refine ⟨b,hb',?_,hb⟩
    rw [← norm_base p hd b (hbase _ hb')]
    dsimp [b]
    rw [map_div, norm_diff, div_one]
  have hNker : J.ker ≤ HN.ker := by
    intro x hx
    obtain ⟨b,hb,hn,_⟩ := hker x hx
    apply Subtype.ext
    change (N x.val.1)^(p^(r-1)) = 1
    rw [hn, ← pow_mul, mul_comm, pow_pred p r hr, hb]
  have hMker : J.ker ≤ HM.ker := by
    intro x hx
    obtain ⟨b,_,hn,hb⟩ := hker x hx
    apply Subtype.ext
    change (x.val.2 : Kˣ)*(N x.val.1)^(p^(t-1)) = 1
    rw [hn, ← pow_mul, mul_comm p (p^(t-1)), pow_pred p t ht, mul_comm]
    exact hb
  let sN := J.liftOfSurjective hJ ⟨HN,hNker⟩
  let sM := J.liftOfSurjective hJ ⟨HM,hMker⟩
  let E : radical σ p r t →* C := (d.comp (radical σ p r t).subtype).codRestrict C
    (fun x => ⟨x.property, norm_diff σ _⟩)
  let δ := (QuotientGroup.mk' B).comp E
  have hE : Function.Surjective E := by
    intro y
    have hy : N (y : Kˣ) = 1 := y.property.2
    have hn : Algebra.norm k ((y : Kˣ) : K) = 1 := by
      apply (algebraMap k K).injective
      simpa [N, liftedNorm] using congrArg (fun u : Kˣ => (u : K)) hy
    obtain ⟨u,hu⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hn
    have hu' : d u = (y : Kˣ) := by
      apply Units.ext
      rw [diff_val]
      exact hu
    exact ⟨⟨u, by change d u ∈ powerSubgroup p r t; rw [hu']; exact y.property.1⟩, Subtype.ext hu'⟩
  have heq (x : radical σ p r t) (a : Kˣ) (z : roots (K := K) (p^r))
      (h : d x = a^(p^t)*(z : Kˣ)) :
      ∃ w : D, w.val = (a,z) ∧ δ x = J w := by
    let w : D := ⟨(a,z), by change a^(p^t)*(z : Kˣ) ∈ C; rw [← h]; exact (E x).property⟩
    refine ⟨w,rfl,?_⟩
    exact congrArg (QuotientGroup.mk' B) (Subtype.ext h)
  refine ⟨B,δ,sN,sM,fun y => Iff.rfl,(QuotientGroup.mk'_surjective B).comp hE,?_,?_,?_⟩
  · intro x y hy
    exact congrArg (QuotientGroup.mk' B) (Subtype.ext hy.symm)
  · intro x a z h
    obtain ⟨w,hw,he⟩ := heq x a z h
    rw [he]
    constructor
    · change ((sN (J w)) : Kˣ) = _
      rw [MonoidHom.liftOfRightInverse_comp_apply]
      exact congrArg (fun x : Kˣ × roots (K := K) (p^r) => (N x.1)^(p^(r-1))) hw
    · change ((sM (J w)) : Kˣ) = _
      rw [MonoidHom.liftOfRightInverse_comp_apply]
      exact congrArg (fun x : Kˣ × roots (K := K) (p^r) => (x.2 : Kˣ)*(N x.1)^(p^(t-1))) hw
  · intro hrt
    let HK : D →* roots (K := K) p := {
      toFun := fun x => ⟨x.val.2, by
        have hn := root_mono hrt (hnr _ _ x.property)
        have hm := hnorm _ _ x.property
        rwa [hn, one_mul] at hm⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    have hKker : J.ker ≤ HK.ker := by
      intro x hx
      obtain ⟨b,hb,_,he⟩ := hker x hx
      apply Subtype.ext
      change (x.val.2 : Kˣ) = 1
      rwa [root_mono hrt hb, one_mul] at he
    let sK := J.liftOfSurjective hJ ⟨HK,hKker⟩
    refine ⟨sK,?_⟩
    intro x a z h
    obtain ⟨w,hw,he⟩ := heq x a z h
    rw [he]
    change ((sK (J w)) : Kˣ) = _
    rw [MonoidHom.liftOfRightInverse_comp_apply]
    exact congrArg (fun x : Kˣ × roots (K := K) (p^r) => (x.2 : Kˣ)) hw

theorem nonmaximal : NonmaximalObstruction := by
  intro k K _ _ _ _ p r t hd hr ht ξ hξ hn hy a z
  constructor
  · rw [mul_pow, root_mono ht hξ, mul_one]
  · rw [map_mul, norm_base p hd ξ hy, mul_pow, ← pow_mul, mul_comm p (p^(r-1)), pow_pred p r hr]
    intro h
    exact hn (mul_left_cancel (h.trans (mul_one _).symm))

end OMA.P_mo_115928

theorem OMA.solution : type_of% @OMA.S_mo_115928.main :=
  ⟨OMA.P_mo_115928.framework, OMA.P_mo_115928.nonmaximal⟩
