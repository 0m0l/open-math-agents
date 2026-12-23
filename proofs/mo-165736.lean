import OMAStatements.S_mo_165736

namespace OMA.P_mo_165736
open OMA.S_mo_165736

lemma mem_cut (g : Vec ≃ₗ[ℂ] Vec) (d : Fin 4) (x : Vec) :
    x ∈ cut g d ↔ ∀ i : Fin 3, d.val ≤ i.val → g.symm x i = 0 := by
  unfold cut
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro h
    exact ⟨g.symm x, h, by simp⟩

noncomputable def shear (i j : Fin 3) (hij : i ≠ j) (t : ℂ) : Vec ≃ₗ[ℂ] Vec where
  toFun v := v + (t * v i) • Pi.single j 1
  invFun v := v - (t * v i) • Pi.single j 1
  map_add' u v := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c v := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv v := by
    ext k
    simp [Pi.single_apply, hij.symm]
  right_inv v := by
    ext k
    simp [Pi.single_apply, hij.symm]

lemma shear_symm_apply (i j : Fin 3) (hij : i ≠ j) (t : ℂ) (x : Vec) :
    (shear i j hij t).symm x = x - (t * x i) • Pi.single j 1 := rfl

lemma pairing_single (j : Fin 3) (x : Vec) : pairing (Pi.single j 1) x = x j := by
  simp [pairing, Pi.single_apply]

lemma dp_ne_zero (D : Finset (Fin 4)) (p q : D) (hM : MapsOnto D p q) :
    p.val.val ≠ 0 := by
  intro h0
  obtain ⟨⟨F, ⟨g, hg⟩, ha, -⟩⟩ := (hM (Pi.single 0 1) 0).mpr (by simp [pairing])
  rw [hg, mem_cut] at ha
  have : g.symm (Pi.single 0 1) = 0 := by
    ext i
    exact ha i (by omega)
  have h2 : (Pi.single 0 1 : Vec) = 0 := by
    simpa using congrArg g this
  have := congrFun h2 0
  simp at this

lemma dq_ne_three (D : Finset (Fin 4)) (p q : D) (hM : MapsOnto D p q) :
    q.val.val ≠ 3 := by
  intro h3
  obtain ⟨⟨F, ⟨g, hg⟩, -, hb⟩⟩ := (hM 0 (Pi.single 0 1)).mpr (by simp [pairing])
  have hx : (Pi.single 0 1 : Vec) ∈ F q := by
    rw [hg, mem_cut]
    intro i hi
    omega
  have := hb _ hx
  rw [pairing_single] at this
  simp at this

lemma dq_lt_dp (D : Finset (Fin 4)) (p q : D) (hM : MapsOnto D p q)
    (j : Fin 3) (hj : q.val.val = j.val) (hjp : j.val < p.val.val) : False := by
  have hne : Nonempty (Fiber D p q (Pi.single j 1) (Pi.single j 1)) := by
    refine ⟨⟨fun k => cut (LinearEquiv.refl ℂ Vec) k.val, ⟨_, fun _ => rfl⟩, ?_, ?_⟩⟩
    · rw [mem_cut]
      intro i hi
      have : i ≠ j := by
        intro h; subst h; omega
      simp [Pi.single_apply, this]
    · intro x hx
      rw [mem_cut] at hx
      rw [pairing_single]
      exact hx j (by omega)
  have := (hM _ _).mp hne
  rw [pairing_single] at this
  simp at this

lemma case_q2 (D : Finset (Fin 4)) (p q : D) (hp : p.val.val ≠ 0) (hq : q.val.val = 2) :
    ¬ Finite (Fiber D p q (Pi.single 0 1) 0) := by
  intro hfin
  let f : ℂ → Fiber D p q (Pi.single 0 1) 0 := fun t =>
    ⟨fun k => cut (shear 1 2 (by decide) t) k.val, ⟨_, fun _ => rfl⟩, by
      rw [mem_cut]
      intro i hi
      rw [shear_symm_apply]
      have : i ≠ 0 := by
        intro h; subst h; simp at hi; omega
      simp [Pi.single_apply, this], by
      intro x _
      simp [pairing]⟩
  have hinj : Function.Injective f := by
    intro s t hst
    have h1 := congrArg (fun F => F.1 q) hst
    simp only [f] at h1
    have hw : (![0, 1, s] : Vec) ∈ cut (shear 1 2 (by decide) s) q.val := by
      rw [mem_cut]
      intro i hi
      rw [shear_symm_apply]
      have : i = 2 := by
        ext; have := i.isLt; omega
      subst this
      simp [Pi.single_apply]
    rw [h1, mem_cut] at hw
    have := hw 2 (by simp [hq])
    rw [shear_symm_apply] at this
    simp [Pi.single_apply] at this
    exact (sub_eq_zero.mp this)
  have : Finite ℂ := Finite.of_injective f hinj
  exact not_finite ℂ

lemma case_11 (D : Finset (Fin 4)) (p q : D) (hp : p.val.val = 1) (hq : q.val.val = 1) :
    ¬ Finite (Fiber D p q 0 (Pi.single 2 1)) := by
  intro hfin
  let f : ℂ → Fiber D p q 0 (Pi.single 2 1) := fun t =>
    ⟨fun k => cut (shear 0 1 (by decide) t) k.val, ⟨_, fun _ => rfl⟩, by
      rw [mem_cut]
      intro i _
      simp, by
      intro x hx
      rw [mem_cut] at hx
      have := hx 2 (by simp [hq])
      rw [shear_symm_apply] at this
      rw [pairing_single]
      simpa [Pi.single_apply] using this⟩
  have hinj : Function.Injective f := by
    intro s t hst
    have h1 := congrArg (fun F => F.1 p) hst
    simp only [f] at h1
    have hw : (![1, s, 0] : Vec) ∈ cut (shear 0 1 (by decide) s) p.val := by
      rw [mem_cut]
      intro i hi
      rw [shear_symm_apply]
      fin_cases i
      · simp at hi; omega
      · simp [Pi.single_apply]
      · simp [Pi.single_apply]
    rw [h1, mem_cut] at hw
    have := hw 1 (by simp [hp])
    rw [shear_symm_apply] at this
    simp [Pi.single_apply] at this
    exact (sub_eq_zero.mp this)
  have : Finite ℂ := Finite.of_injective f hinj
  exact not_finite ℂ

end OMA.P_mo_165736

open OMA.P_mo_165736 in
/-- MapsOnto forces 1 ≤ dim p ≤ dim q ≤ 2; then a shear family gives an infinite fiber over an orbit of codimension 2. -/
theorem OMA.solution : type_of% @OMA.S_mo_165736.main := by
  intro D _ _ p q hM hS
  have h0 := dp_ne_zero D p q hM
  have h3 := dq_ne_three D p q hM
  have hpl := p.val.isLt
  have hql := q.val.isLt
  by_cases hq2 : q.val.val = 2
  · exact case_q2 D p q h0 hq2
      (hS _ _ (by simp [OMA.S_mo_165736.pairing]) (by simp [OMA.S_mo_165736.orbitCodim]))
  · by_cases hlt : q.val.val < p.val.val
    · exact dq_lt_dp D p q hM ⟨q.val.val, by omega⟩ rfl hlt
    · have hp1 : p.val.val = 1 := by omega
      have hq1 : q.val.val = 1 := by omega
      exact case_11 D p q hp1 hq1
        (hS _ _ (by simp [OMA.S_mo_165736.pairing]) (by simp [OMA.S_mo_165736.orbitCodim]))
