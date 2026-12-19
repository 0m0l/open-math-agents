import OMAStatements.S_mo_430377

open OMA.S_mo_430377

noncomputable section

namespace HigherLimDisproof

open Classical

abbrev I := ℕ → ℕ
abbrev E0 := I →₀ ℂ
abbrev Edge := { p : I × I // p.1 ≤ p.2 }
abbrev E1 := Edge →₀ ℂ

def edge (u v : I) (h : u ≤ v) : Edge := ⟨(u, v), h⟩
def e0 (u : I) : E0 := Finsupp.single u (1 : ℂ)
def e1 (u v : I) (h : u ≤ v) : E1 := Finsupp.single (edge u v h) (1 : ℂ)

def d1 : E1 →ₗ[ℂ] E0 :=
  Finsupp.linearCombination ℂ (fun p : Edge => e0 p.1.2 - e0 p.1.1)

lemma d1_e1 (u v : I) (h : u ≤ v) : d1 (e1 u v h) = e0 v - e0 u := by
  simp [d1, e1, edge]

def P1 (i : I) : Submodule ℂ E1 where
  carrier := { β : E1 | ∀ p : Edge, β p ≠ 0 → i ≤ p.1.1 }
  add_mem' {a b} ha hb p hp := by
    by_contra h
    have ha0 : a p = 0 := Classical.by_contradiction fun hne => h (ha p hne)
    have hb0 : b p = 0 := Classical.by_contradiction fun hne => h (hb p hne)
    exact hp (by simp [ha0, hb0])
  zero_mem' p hp := absurd rfl hp
  smul_mem' c {a} ha p hp := ha p (fun h0 => hp (by simp [h0]))

def Y (i : I) : Submodule ℂ E1 := P1 i ⊓ LinearMap.ker d1

lemma Y_mono {i j : I} (h : i ≤ j) : Y j ≤ Y i := by
  rintro x ⟨hx1, hx2⟩
  exact ⟨fun p hp => le_trans h (hx1 p hp), hx2⟩

def ProdY (i : I) : Type := ∀ j : { j : I // j ≤ i }, Y j

instance (i : I) : AddCommGroup (ProdY i) := Pi.addCommGroup
instance (i : I) : Module ℂ (ProdY i) := Pi.module _ _ _

def incl (i : I) : Y i →ₗ[ℂ] ProdY i where
  toFun y j := ⟨y.1, Y_mono j.2 y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Q_obj (i : I) : Type := ProdY i ⧸ LinearMap.range (incl i)

instance (i : I) : AddCommGroup (Q_obj i) := Submodule.Quotient.addCommGroup _
instance (i : I) : Module ℂ (Q_obj i) := Submodule.Quotient.module _

def proj {i j : I} (h : i ≤ j) : ProdY j →ₗ[ℂ] ProdY i where
  toFun f u := f ⟨u.1, le_trans u.2 h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma proj_surj {i j : I} (h : i ≤ j) : Function.Surjective (proj h) := by
  intro g
  refine ⟨fun u => if hu : u.1 ≤ i then g ⟨u.1, hu⟩ else 0, ?_⟩
  funext u
  exact dif_pos u.2

def qMap {i j : I} (h : i ≤ j) : Q_obj j →ₗ[ℂ] Q_obj i :=
  Submodule.mapQ (LinearMap.range (incl j)) (LinearMap.range (incl i)) (proj h) <| by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨y.1, Y_mono h y.2⟩, rfl⟩

def Q : InverseSystem I where
  obj := Q_obj
  map := @qMap
  map_id _ x := Submodule.Quotient.induction_on _ x fun _ => rfl
  map_comp _ _ x := Submodule.Quotient.induction_on _ x fun _ => rfl

lemma Q_splitSurjective : SplitSurjective Q := by
  intro i j hij
  have hsurj : Function.Surjective (Q.map hij) := by
    intro q
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨f, rfl⟩ := proj_surj hij g
    exact ⟨Submodule.Quotient.mk f, rfl⟩
  obtain ⟨s, hs⟩ := (Q.map hij).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨s, fun x => LinearMap.congr_fun hs x⟩

def y3 (u i j : I) (hui : u ≤ i) (hij : i ≤ j) : E1 :=
  e1 i j hij - e1 u j (le_trans hui hij) + e1 u i hui

lemma y3_mem_Y (u i j : I) (hui : u ≤ i) (hij : i ≤ j) : y3 u i j hui hij ∈ Y u := by
  refine ⟨?_, ?_⟩
  · refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
    · intro p hp
      rw [e1, Finsupp.single_apply] at hp
      split_ifs at hp with h
      · subst h; exact hui
      · exact absurd rfl hp
    · intro p hp
      rw [e1, Finsupp.single_apply] at hp
      split_ifs at hp with h
      · subst h; exact le_refl u
      · exact absurd rfl hp
    · intro p hp
      rw [e1, Finsupp.single_apply] at hp
      split_ifs at hp with h
      · subst h; exact le_refl u
      · exact absurd rfl hp
  · change d1 (y3 u i j hui hij) = 0
    rw [y3, map_add, map_sub, d1_e1, d1_e1, d1_e1]
    abel

def pij (i j : I) (hij : i ≤ j) : ProdY i :=
  fun u => ⟨y3 u.1 i j u.2 hij, y3_mem_Y u.1 i j u.2 hij⟩

def cocycle : RoosC1 Q :=
  fun i j hij => Submodule.Quotient.mk (pij i j hij)

lemma cocycle_closed : ∀ i₀ i₁ i₂ h01 h12, roosD1 Q cocycle i₀ i₁ i₂ h01 h12 = 0 := by
  intro i₀ i₁ i₂ h01 h12
  simp only [roosD1, cocycle, Q, qMap]
  change (Submodule.Quotient.mk
    (proj h01 (pij i₁ i₂ h12) - pij i₀ i₂ (le_trans h01 h12) + pij i₀ i₁ h01) : Q_obj i₀) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨y3 i₀ i₁ i₂ h01 h12, y3_mem_Y i₀ i₁ i₂ h01 h12⟩, ?_⟩
  funext u
  apply Subtype.ext
  change y3 i₀ i₁ i₂ h01 h12 =
    y3 u.1 i₁ i₂ (le_trans u.2 h01) h12 - y3 u.1 i₀ i₂ u.2 (le_trans h01 h12) + y3 u.1 i₀ i₁ u.2 h01
  simp only [y3]
  abel

def botI : I := fun _ => 0

lemma botI_le (i : I) : botI ≤ i := fun _ => Nat.zero_le _

def succI (u : I) : I := fun n => u n + 1

lemma not_succI_le (u : I) : ¬ (succI u ≤ u) := fun h => Nat.not_succ_le_self (u 0) (h 0)

lemma not_Lim1Vanishes_Q : ¬ Lim1Vanishes Q := by
  intro hvan
  classical
  obtain ⟨x, hx⟩ := hvan cocycle cocycle_closed
  choose xtilde hxtilde using fun i => Submodule.Quotient.mk_surjective (LinearMap.range (incl i)) (x i)
  let w : I → E1 := fun i => (xtilde i ⟨botI, botI_le i⟩).1
  let t : I → E1 := fun i => e1 botI i (botI_le i) + w i
  have hdt : ∀ i : I, d1 (t i) = e0 i - e0 botI := by
    intro i
    have hw : w i ∈ LinearMap.ker d1 := (xtilde i ⟨botI, botI_le i⟩).2.2
    rw [LinearMap.mem_ker] at hw
    simp [t, d1_e1, hw]
  have hdiff : ∀ {i j : I} (hij : i ≤ j), t j - t i ∈ P1 i := by
    intro i j hij
    have hq : Q.map hij (x j) - x i = cocycle i j hij := congrFun (congrFun (congrFun hx i) j) hij
    rw [← hxtilde j, ← hxtilde i, ← sub_eq_zero] at hq
    change (Submodule.Quotient.mk (proj hij (xtilde j) - xtilde i - pij i j hij) : Q_obj i) = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨z, hz⟩ := hq
    have hz0 := congrArg (fun f : ProdY i => (f ⟨botI, botI_le i⟩).1) hz
    change z.1 = w j - w i - (e1 i j hij - e1 botI j (botI_le j) + e1 botI i (botI_le i)) at hz0
    have hEq : t j - t i = e1 i j hij + z.1 := by
      rw [hz0]
      simp only [t]
      abel
    rw [hEq]
    refine Submodule.add_mem _ ?_ z.2.1
    intro p hp
    rw [e1, Finsupp.single_apply] at hp
    split_ifs at hp with h
    · subst h; exact le_refl i
    · exact absurd rfl hp
  let c_inf : Edge → ℂ := fun p => (t (succI p.1.1)) p
  have ht_eq : ∀ (a : I) (p : Edge), ¬ (a ≤ p.1.1) → (t a) p = c_inf p := by
    intro a p ha
    let b : I := fun n => max (a n) (succI p.1.1 n)
    have hab : a ≤ b := fun n => le_max_left _ _
    have hsb : succI p.1.1 ≤ b := fun n => le_max_right _ _
    have h1 : (t b - t a) p = 0 := Classical.by_contradiction fun hne => ha (hdiff hab p hne)
    have h2 : (t b - t (succI p.1.1)) p = 0 :=
      Classical.by_contradiction fun hne => not_succI_le p.1.1 (hdiff hsb p hne)
    simp only [Finsupp.sub_apply, sub_eq_zero] at h1 h2
    exact h1.symm.trans h2
  have hc_fin : { p : Edge | c_inf p ≠ 0 }.Finite := by
    by_contra hinf
    let S : Set Edge := { p : Edge | c_inf p ≠ 0 }
    let R : Set I := { u : I | ∃ p ∈ S, p.1.1 = u }
    by_cases hR : R.Finite
    · have hunion : S ⊆ ⋃ u ∈ R, { p : Edge | p ∈ S ∧ p.1.1 = u } := by
        intro p hp; exact Set.mem_biUnion ⟨p, hp, rfl⟩ ⟨hp, rfl⟩
      have hfib : ∃ u ∈ R, ¬ { p : Edge | p ∈ S ∧ p.1.1 = u }.Finite := by
        by_contra hall
        push Not at hall
        exact hinf ((hR.biUnion hall).subset hunion)
      obtain ⟨u, _, hu_inf⟩ := hfib
      let a := succI u
      have hsub : { p : Edge | p ∈ S ∧ p.1.1 = u } ⊆ ↑(t a).support := by
        intro p ⟨hpS, hpu⟩
        rw [Finset.mem_coe, Finsupp.mem_support_iff, ht_eq a p (by rw [hpu]; exact not_succI_le u)]
        exact hpS
      exact hu_inf ((t a).support.finite_toSet.subset hsub)
    · have hR_inf : R.Infinite := hR
      let f := hR_inf.natEmbedding
      let a : I := fun n => (f n).1 n + 1
      have hp_exists : ∀ n : ℕ, ∃ p ∈ S, p.1.1 = (f n).1 := fun n => (f n).2
      choose p_seq hp_mem hp_eq using hp_exists
      have hp_inj : Function.Injective p_seq := by
        intro m n hmn
        apply f.injective
        apply Subtype.ext
        rw [← hp_eq m, ← hp_eq n, hmn]
      have hsub : Set.range p_seq ⊆ ↑(t a).support := by
        rintro _ ⟨n, rfl⟩
        have hnot : ¬ (a ≤ (p_seq n).1.1) := by
          intro hle
          have := hle n
          rw [hp_eq n] at this
          exact Nat.not_succ_le_self ((f n).1 n) this
        rw [Finset.mem_coe, Finsupp.mem_support_iff, ht_eq a (p_seq n) hnot]
        exact hp_mem n
      exact (Set.infinite_range_of_injective hp_inj) ((t a).support.finite_toSet.subset hsub)
  let S_inf : Finset Edge := hc_fin.toFinset
  let U : Finset I := insert botI (S_inf.image (fun p => p.1.1) ∪ S_inf.image (fun p => p.1.2))
  let a : I := fun n => U.sup (fun u => u n) + 1
  have ha_not_le : ∀ u ∈ U, ¬ (a ≤ u) := by
    intro u hu hle
    have h1 : u 0 ≤ U.sup (fun v => v 0) := Finset.le_sup (f := fun v : I => v 0) hu
    exact Nat.not_succ_le_self (U.sup (fun v => v 0)) (le_trans (hle 0) h1)
  have ha_not_mem : a ∉ U := fun hmem => ha_not_le a hmem (le_refl a)
  let t_inf : E1 := ∑ p ∈ S_inf, c_inf p • Finsupp.single p (1 : ℂ)
  let t_rem : E1 := t a - t_inf
  have ht_inf_apply : ∀ p : Edge, t_inf p = if p ∈ S_inf then c_inf p else 0 := by
    intro p
    simp only [t_inf, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ S_inf
    · rw [if_pos hp, Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro h; exact absurd hp h
    · rw [if_neg hp]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      simp [hqp]
  have ht_rem_mem : t_rem ∈ P1 a := by
    intro p hp
    by_contra hnot
    have hta : (t a) p = c_inf p := ht_eq a p hnot
    have hc0 : t_rem p = 0 := by
      simp only [t_rem, Finsupp.sub_apply, hta, ht_inf_apply]
      by_cases hmem : p ∈ S_inf
      · simp [hmem]
      · have hzero : c_inf p = 0 := by
          by_contra hne
          exact hmem (hc_fin.mem_toFinset.mpr hne)
        simp [hmem, hzero]
    exact hp hc0
  let sumU : E0 →ₗ[ℂ] ℂ :=
    { toFun := fun α => ∑ u ∈ U, α u
      map_add' := fun α β => by simp [Finset.sum_add_distrib]
      map_smul' := fun c α => by simp [Finset.mul_sum] }
  have hsum_e0 : ∀ u : I, sumU (e0 u) = if u ∈ U then 1 else 0 := by
    intro u
    change ∑ v ∈ U, (Finsupp.single u (1 : ℂ)) v = if u ∈ U then 1 else 0
    by_cases hu : u ∈ U
    · rw [if_pos hu, Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [Finsupp.single_apply, hvu]
      · intro h; exact absurd hu h
    · rw [if_neg hu]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvu : v ≠ u := fun h => hu (h ▸ hv)
      simp [Finsupp.single_apply, hvu]
  have hLHS : sumU (d1 (t a)) = -1 := by
    rw [hdt a, map_sub, hsum_e0 a, hsum_e0 botI, if_neg ha_not_mem,
      if_pos (Finset.mem_insert_self botI _)]
    norm_num
  have hinf_zero : sumU (d1 t_inf) = 0 := by
    simp only [t_inf, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp1 : p.1.1 ∈ U := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    have hp2 : p.1.2 ∈ U := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    have hd : d1 (Finsupp.single p (1 : ℂ)) = e0 p.1.2 - e0 p.1.1 := by simp [d1]
    rw [hd, map_sub, hsum_e0, hsum_e0, if_pos hp2, if_pos hp1]
    ring
  have hrem_zero : sumU (d1 t_rem) = 0 := by
    rw [d1, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpa : a ≤ p.1.1 := ht_rem_mem p (Finsupp.mem_support_iff.mp hp)
    have hp1_not : p.1.1 ∉ U := fun hmem => ha_not_le p.1.1 hmem hpa
    have hp2_not : p.1.2 ∉ U := fun hmem => ha_not_le p.1.2 hmem (le_trans hpa p.2)
    rw [map_smul, map_sub, hsum_e0, hsum_e0, if_neg hp2_not, if_neg hp1_not]
    simp
  have hsum_ta : d1 (t a) = d1 t_inf + d1 t_rem := by
    rw [← map_add, show t_inf + t_rem = t a by simp [t_rem]]
  rw [hsum_ta, map_add, hinf_zero, hrem_zero, add_zero] at hLHS
  norm_num at hLHS

end HigherLimDisproof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430377.main) := by
  intro h
  exact HigherLimDisproof.not_Lim1Vanishes_Q (h ℕ HigherLimDisproof.Q HigherLimDisproof.Q_splitSurjective)
