import OMAStatements.S_mo_497228
open scoped ContDiff
noncomputable section
open OMA.S_mo_497228.MO
namespace MO
open scoped ContDiff
variable {n : ℕ} {a : Fin n → ℕ} {k d b : ℕ} {f : E n → ℝ} {Y : VF n}

def shom {n : ℕ} (a : Fin n → ℕ) (k : ℕ) (f : E n → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x, f (dil a t x) = t ^ k * f x

private def hDil (a : Fin n → ℕ) (t : ℝ) : E n →L[ℝ] E n :=
  ContinuousLinearMap.pi fun i =>
    t ^ a i • (ContinuousLinearMap.proj i : E n →L[ℝ] ℝ)

private theorem weightDer (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t : ℝ, 0 < t → ∀ x, t ^ b * f (dil a t x) = t ^ k * f x)
    (hY : homog a d Y) (t : ℝ) (ht : 0 < t) (x : E n) :
    t ^ (b+d) * fderiv ℝ f (dil a t x) (Y (dil a t x)) =
      t ^ k * fderiv ℝ f x (Y x) := by
  let D := hDil a t
  have hd : D (Y x) = t ^ d • Y (D x) := by
    funext i
    exact (hY t ht x i).symm
  have he : t ^ b • (f ∘ D) = t ^ k • f := funext (hf' t ht)
  have df := hf.differentiable (by simp)
  have h := congrArg (fun g : E n → ℝ => fderiv ℝ g x) he
  change fderiv ℝ (t ^ b • (f ∘ D)) x = fderiv ℝ (t ^ k • f) x at h
  rw [fderiv_const_smul ((df (D x)).comp x D.differentiableAt),
      fderiv_const_smul (df x), fderiv_comp x (df (D x)) D.differentiableAt,
      D.fderiv] at h
  have h' := DFunLike.congr_fun h (Y x)
  rw [smul_apply, ContinuousLinearMap.comp_apply, hd,
    map_smul, smul_apply] at h'
  rw [pow_add, mul_assoc]
  exact h'

private theorem weightAtZero
    (hf' : ∀ t : ℝ, 0 < t → ∀ x, t ^ b * f (dil a t x) = t ^ k * f x)
    (hne : k ≠ b) : f 0 = 0 := by
  have h := hf' 2 (by norm_num) 0
  have hz : dil a 2 0 = 0 := by ext; simp [dil]
  rw [hz] at h
  by_contra hn
  exact hne ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
    (mul_right_cancel₀ hn h.symm))

private theorem weightConst (ha : ∀ i, 0 < a i) (hf : Continuous f)
    (hf' : ∀ t : ℝ, 0 < t → ∀ x, t ^ b * f (dil a t x) = t ^ k * f x)
    (hle : k ≤ b) (x : E n) : f x = f 0 := by
  have h : Set.EqOn (fun t : ℝ => t ^ (b-k) * f (dil a t x)) (fun _ => f x)
      (Set.Ioi 0) := by
    intro t ht
    change 0 < t at ht
    apply mul_left_cancel₀ (pow_ne_zero k ht.ne')
    change t ^ k * (t ^ (b-k) * f (dil a t x)) = t ^ k * f x
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle, hf' t ht]
  have hd : Continuous (fun t => dil a t x) :=
    continuous_pi fun i => (continuous_id.pow (a i)).mul continuous_const
  have hh := h.closure ((continuous_id.pow (b-k)).mul (hf.comp hd)) continuous_const
    (show (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) by simp [closure_Ioi])
  change (0 : ℝ) ^ (b-k) * f (dil a 0 x) = f x at hh
  have hz : dil a 0 x = 0 := by
    funext i
    simp [dil, zero_pow (ha i).ne']
  rw [hz] at hh
  rcases hle.eq_or_lt with he|hlt
  · simpa [he] using hh.symm
  · simpa [weightAtZero hf' hlt.ne] using hh.symm

private theorem weightHom (ha : ∀ i, 0 < a i) (hf : Continuous f)
    (hf' : ∀ t : ℝ, 0 < t → ∀ x, t ^ b * f (dil a t x) = t ^ k * f x) :
    shom a (k-b) f ∧ (k < b → f = 0) := by
  have hz : k < b → f = 0 := by
    intro h
    funext x
    exact (weightConst ha hf hf' h.le x).trans (weightAtZero hf' h.ne)
  refine ⟨?_, hz⟩
  intro t ht x
  rcases le_or_gt b k with h | h
  · apply mul_left_cancel₀ (pow_ne_zero b ht.ne')
    rw [hf' t ht, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  · simp [hz h]

theorem hcoord (ha : ∀ i, 0 < a i) (hY : ContDiff ℝ ∞ Y) (hY' : homog a d Y)
    (i : Fin n) : shom a (a i - d) (fun x => Y x i) :=
  (weightHom ha (contDiff_pi.mp hY i).continuous (fun t ht x => hY' t ht x i)).1

theorem sder (ha : ∀ i, 0 < a i) (hf : ContDiff ℝ ∞ f) (hf' : shom a k f)
    (hY : ContDiff ℝ ∞ Y) (hY' : homog a d Y) :
    let g := fun x => fderiv ℝ f x (Y x)
    ContDiff ℝ ∞ g ∧ shom a (k-d) g ∧ (k < d → g = 0) := by
  have hg : ContDiff ℝ ∞ (fun x => fderiv ℝ f x (Y x)) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply hY
  refine ⟨hg, weightHom ha hg.continuous ?_⟩
  intro t ht x
  simpa only [zero_add] using weightDer (b := 0) (k := k) hf
    (fun u hu y => by rw [pow_zero, one_mul, hf' u hu]) hY' t ht x

private theorem hDir {e : ℕ} {Z : VF n} (hY : homog a d Y)
    (hZ : ContDiff ℝ ∞ Z) (hZ' : homog a e Z) (t : ℝ) (ht : 0 < t)
    (x : E n) (i : Fin n) :
    t ^ (d+e) * fderiv ℝ Z (dil a t x) (Y (dil a t x)) i =
      t ^ a i * fderiv ℝ Z x (Y x) i := by
  have h := weightDer (b := e) (k := a i) (contDiff_pi.mp hZ i)
    (fun u hu y => hZ' u hu y i) hY t ht x
  have df := hZ.differentiable (by simp)
  rw [Nat.add_comm e d, fderiv_apply (df (dil a t x)), fderiv_apply (df x)] at h
  exact h

theorem genGood {m : ℕ} {X : Fin m → VF n} (ha : ∀ i, 0 < a i)
    (hx : ∀ j, ContDiff ℝ ∞ (X j) ∧ homog a 1 (X j)) {d Y} (h : Gen X d Y) :
    ContDiff ℝ ∞ Y ∧ homog a d Y ∧ (∀ i, a i ≠ d → Y 0 i = 0) ∧
      (∀ x i, a i ≤ d → Y x i = Y 0 i) := by
  have good : ContDiff ℝ ∞ Y ∧ homog a d Y := by
    induction h with
    | base j => exact hx j
    | zero d =>
      exact ⟨contDiff_const, fun t ht x i => by simp⟩
    | add _ _ ih ig =>
      refine ⟨ih.1.add ig.1, ?_⟩
      intro t ht x i
      simp only [Pi.add_apply, mul_add, ih.2 t ht x i, ig.2 t ht x i]
    | smul c _ ih =>
      refine ⟨ih.1.const_smul c, ?_⟩
      intro t ht x i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, ih.2 t ht x i, mul_left_comm]
    | @br d e U V _ _ ih ig =>
      refine ⟨ih.1.lieBracket_vectorField ig.1 (by simp), ?_⟩
      intro t ht x i
      simp only [VectorField.lieBracket, Pi.sub_apply, mul_sub]
      rw [hDir ih.2 ig.1 ig.2 t ht x i, Nat.add_comm d e, hDir ig.2 ih.1 ih.2 t ht x i]
  refine ⟨good.1, good.2, ?_, ?_⟩
  · intro i hi
    exact weightAtZero (f := fun x => Y x i) (a := a) (k := a i) (b := d)
      (fun t ht x => good.2 t ht x i) hi
  · intro x i hi
    exact weightConst ha (contDiff_pi.mp good.1 i).continuous
      (fun t ht y => good.2 t ht y i) hi x

end MO
namespace MO
noncomputable section
open Module
variable {n : ℕ} (a : Fin n → ℕ) (L : ℕ → Submodule ℝ (VF n))

-- Projection to an individual weight extracts the desired homogeneous layer at 0.
theorem weightFrame
    (hs : ∀ d (Y : VF n), Y ∈ L d → ∀ i, a i ≠ d → Y 0 i = 0)
    (ht : (⨆ d, (L d).map (ev 0)) = ⊤) :
    ∀ i, ∃ Y ∈ L (a i), Y 0 = Pi.single i 1 := by
  intro i
  let P : E n →ₗ[ℝ] E n :=
    { toFun := fun x j => if a j = a i then x j else 0
      map_add' := by intro x y; funext j; by_cases h : a j = a i <;> simp [h]
      map_smul' := by intro c x; funext j; by_cases h : a j = a i <;> simp [h] }
  have hle : (⨆ d, (L d).map (ev 0)) ≤ ((L (a i)).map (ev 0)).comap P := by
    refine iSup_le fun d v hv => ?_
    obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.mp hv
    change P (Y 0) ∈ (L (a i)).map (ev 0)
    by_cases hd : a i = d
    · subst d
      refine Submodule.mem_map.mpr ⟨Y, hY, ?_⟩
      funext j
      change Y 0 j = if a j = a i then Y 0 j else 0
      split
      · rfl
      · exact hs _ _ hY j ‹_›
    · have he : P (Y 0) = 0 := by
        funext j
        change (if a j = a i then Y 0 j else 0) = 0
        split
        · exact hs _ _ hY j (by grind)
        · rfl
      rw [he]
      exact Submodule.zero_mem _
  rw [ht] at hle
  have hm : P (Pi.single i 1) ∈ (L (a i)).map (ev 0) :=
    hle (Submodule.mem_top : (Pi.single i 1 : E n) ∈ (⊤ : Submodule ℝ (E n)))
  have he : P (Pi.single i 1) = Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · subst j; simp [P]
    · simp [P, h]
  rw [he] at hm
  exact Submodule.mem_map.mp hm

private theorem flagMonoR (p : E n) : Monotone (flag L p) := by
  intro d e h
  exact iSup_le fun k => iSup_le fun hk =>
    le_iSup_of_le k (le_iSup_of_le (hk.trans h) le_rfl)

private theorem flagMemR (p : E n) (d j : ℕ) (hd : d ≤ j) (Y : VF n) (hy : Y ∈ L d) :
    Y p ∈ flag L p j := by
  have h : (L d).map (ev p) ≤ flag L p j :=
    le_iSup_of_le d (le_iSup_of_le hd le_rfl)
  exact h (Submodule.mem_map.mpr ⟨Y,hy,rfl⟩)

private def rankProj (p : E n) (d : ℕ) :
    flag L p d →ₗ[ℝ] ({i : Fin n // a i ≤ d} → ℝ) :=
  { toFun := fun v i => v.val i.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

-- Solve the triangular system one weight at a time.
private theorem rankProjOnto
    (ha : ∀ i, 0 < a i)
    (hf : ∀ i, ∃ Y ∈ L (a i), Y 0 = Pi.single i 1)
    (hc : ∀ d x (Y : VF n), Y ∈ L d → ∀ i, a i ≤ d → Y x i = Y 0 i)
    (p : E n) (d : ℕ) : Function.Surjective (rankProj a L p d) := by
  choose Y hY he using hf
  intro f
  let g : E n := fun i => if h : a i ≤ d then f ⟨i,h⟩ else 0
  have solve : ∀ j : ℕ, ∃ v ∈ flag L p j, ∀ i, a i ≤ j → v i = g i := by
    intro j
    induction j with
    | zero =>
      exact ⟨0, Submodule.zero_mem _, fun i hi => absurd hi (not_le.mpr (ha i))⟩
    | succ j ih =>
      obtain ⟨v,hv,hg⟩ := ih
      let s := Finset.univ.filter fun k => a k = j + 1
      refine ⟨v + ∑ k ∈ s, (g k - v k) • Y k p, ?_, ?_⟩
      · refine Submodule.add_mem _ (flagMonoR L p (Nat.le_succ j) hv) ?_
        refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
        exact flagMemR L p _ _ (Finset.mem_filter.mp hk).2.le _ (hY k)
      · intro i hi
        rw [Pi.add_apply, Finset.sum_apply]
        have heq : (∑ k ∈ s, ((g k - v k) • Y k p) i) =
            ∑ k ∈ s, if k = i then g i - v i else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : a i ≤ a k := hi.trans (Finset.mem_filter.mp hk).2.ge
          rw [Pi.smul_apply, hc _ _ _ (hY k) i hki, he k]
          by_cases h : k = i
          · subst k; simp
          · simp [h, Ne.symm h]
        rw [heq, Finset.sum_ite_eq']
        by_cases h : a i = j + 1
        · simp [s, h]
        · simp [s, h, hg i (by omega)]
  obtain ⟨v,hv,hg⟩ := solve d
  refine ⟨⟨v,hv⟩, ?_⟩
  funext i
  change v i.val = f i
  rw [hg _ i.property]
  simp [g, i.property]

private theorem rankSum (v : ℕ → ℕ) (hv : Monotone v) (r : ℕ) :
    (∑ j ∈ Finset.range r, (j+1) * (v (j+1) - v j)) +
      (∑ j ∈ Finset.range r, v j) = r * v r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_sub]
    have h := Nat.mul_le_mul_left (r+1) (hv (Nat.le_succ r))
    rw [Nat.succ_mul r (v r)] at h
    rw [Nat.succ_mul r (v r)]
    simp only [Nat.succ_eq_add_one] at h ⊢
    omega

private theorem rankCount (r : ℕ) :
    r * n ≤ (∑ i, a i) +
      ∑ j ∈ Finset.range r, Fintype.card {i : Fin n // a i ≤ j} := by
  simp_rw [Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_comm (s := Finset.range r), ← Finset.sum_add_distrib]
  have hn : r * n = ∑ _i : Fin n, r := by simp [Nat.mul_comm]
  rw [hn]
  refine Finset.sum_le_sum fun i _ => ?_
  clear hn
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    split <;> omega

private theorem rankEqR (v : ℕ → ℕ) (hv : Monotone v)
    (hb : ∀ j, Fintype.card {i : Fin n // a i ≤ j} ≤ v j)
    (r : ℕ) (hr : ∀ j, r ≤ j → v j = n)
    (hm : (∑ j ∈ Finset.range r, (j+1) * (v (j+1) - v j)) = ∑ i, a i)
    (d : ℕ) : v d = Fintype.card {i : Fin n // a i ≤ d} := by
  have hsum : ∀ k, (∑ j ∈ Finset.range (r+k), (j+1) * (v (j+1) - v j)) = ∑ i, a i := by
    intro k
    induction k with
    | zero => exact hm
    | succ k ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, ih, hr (r+k) (by omega),
        hr (r+k+1) (by omega)]
      simp
  have h := rankSum v hv (r+(d+1))
  rw [hsum, hr (r+(d+1)) (by omega)] at h
  have hc := rankCount a (r+(d+1))
  refine le_antisymm ?_ (hb d)
  by_contra! hlt
  have hlt' : (∑ j ∈ Finset.range (r+(d+1)), Fintype.card {i : Fin n // a i ≤ j}) <
      ∑ j ∈ Finset.range (r+(d+1)), v j :=
    Finset.sum_lt_sum (fun j _ => hb j) ⟨d, Finset.mem_range.mpr (by omega), hlt⟩
  omega

theorem rankKey (ha : ∀ i, 0 < a i)
    (hs : ∀ d (Y : VF n), Y ∈ L d → ∀ i, a i ≠ d → Y 0 i = 0)
    (ht : (⨆ d, (L d).map (ev 0)) = ⊤)
    (hc : ∀ d x (Y : VF n), Y ∈ L d → ∀ i, a i ≤ d → Y x i = Y 0 i)
    (p : E n) (hp : maximal a L p) :
    (∀ i, ∃ Y ∈ L (a i), Y 0 = Pi.single i 1) ∧
      ∀ d (Y : VF n), Y ∈ L d → Y 0 = 0 → Y p = 0 := by
  have hf := weightFrame a L hs ht
  refine ⟨hf, ?_⟩
  obtain ⟨r,hr,hm⟩ := hp
  let v := fun j => finrank ℝ (flag L p j)
  have hv : Monotone v := fun _ _ h => Submodule.finrank_mono (flagMonoR L p h)
  have hon := rankProjOnto a L ha hf hc p
  have hb : ∀ j, Fintype.card {i : Fin n // a i ≤ j} ≤ v j := by
    intro j
    rw [← finrank_pi ℝ]
    exact LinearMap.finrank_le_finrank_of_surjective (hon j)
  have hr' : ∀ j, r ≤ j → v j = n := by
    intro j hj
    have htj : flag L p j = ⊤ := top_unique (hr.ge.trans (flagMonoR L p hj))
    change finrank ℝ (flag L p j) = n
    rw [htj, finrank_top]
    exact (finrank_pi ℝ).trans (Fintype.card_fin n)
  intro d Y hy h0
  have he := rankEqR a v hv hb r hr' hm d
  rw [← finrank_pi ℝ] at he
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr (hon d)
  let u : flag L p d := ⟨Y p, flagMemR L p d d le_rfl Y hy⟩
  have hu : u = 0 := by
    apply hinj
    rw [map_zero]
    funext i
    change Y p i.val = 0
    rw [hc _ _ _ hy _ i.property, h0]
    rfl
  exact congrArg Subtype.val hu

end
end MO
namespace MO

-- Correcting all coordinates in parallel fixes one new weight at every step.
theorem triInv {n : ℕ} {a : Fin n → ℕ} {F : VF n} (hf : ContDiff ℝ ∞ F)
    (ht : ∀ x y : E n, ∀ i, (∀ j, a j < a i → x j = y j) → F x i - x i = F y i - y i) :
    ∃ e : E n ≃ E n, (∀ x, e x = F x) ∧ ContDiff ℝ ∞ e.symm := by
  have aux : ∀ r : ℕ, ∃ G : VF n, ContDiff ℝ ∞ G ∧
      ∀ i, a i < r → ∀ x, G (F x) i = x i ∧ F (G x) i = x i := by
    intro r
    induction r with
    | zero => exact ⟨id, contDiff_id, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ r ih =>
      obtain ⟨G,hg,h⟩ := ih
      let H : VF n := fun x => x - (F (G x) - G x)
      have hh : ContDiff ℝ ∞ H := contDiff_id.sub ((hf.comp hg).sub hg)
      refine ⟨H,hh,?_⟩
      intro i hi x
      constructor
      · have he := ht (G (F x)) x i (fun j hj => (h j (by omega) x).1)
        change F x i - (F (G (F x)) i - G (F x) i) = x i
        rw [he]
        ring
      · have he := ht (H x) (G x) i (by
          intro j hj
          change x j - (F (G x) j - G x j) = G x j
          rw [(h j (by omega) x).2]
          ring)
        have hxi : H x i = x i - (F (G x) i - G x i) := rfl
        linarith only [he, hxi]
  obtain ⟨G,hg,h⟩ := aux (Finset.univ.sup a + 1)
  have hb : ∀ i, a i < Finset.univ.sup a + 1 :=
    fun i => Nat.lt_succ_of_le (Finset.le_sup (f := a) (Finset.mem_univ i))
  exact ⟨⟨F, G, fun x => funext fun i => (h i (hb i) x).1,
    fun x => funext fun i => (h i (hb i) x).2⟩, fun _ => rfl, hg⟩

end MO
namespace MO
theorem initial {n m : ℕ} {a : Fin n → ℕ} {X : Fin m → VF n}
    (ha : ∀ i, 0 < a i) (hx : ∀ j, ContDiff ℝ ∞ (X j) ∧ homog a 1 (X j))
    (ht : (⨆ d, (words X d).map (ev 0)) = ⊤) (p : E n) (hp : maximal a (words X) p) :
    (∀ i, ∃ Y, Gen X (a i) Y ∧ Y 0 = Pi.single i 1) ∧
    ∃ A : E n →L[ℝ] E n, ∀ d Y, Gen X d Y → A (Y 0) = Y p := by
  obtain ⟨hf,hk⟩ := rankKey a (words X) ha
    (fun _ _ h => (genGood ha hx h).2.2.1) ht
    (fun _ x _ h => (genGood ha hx h).2.2.2 x) p hp
  refine ⟨hf,?_⟩
  choose B hB he using hf
  let A : E n →ₗ[ℝ] E n :=
    { toFun := fun v => ∑ i, v i • B i p
      map_add' := by intro u v; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c v; simp only [Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum] }
  refine ⟨A.toContinuousLinearMap, ?_⟩
  intro d Y hy
  let Z : VF n := ∑ i, Y 0 i • B i
  have hz : Z ∈ words X d := by
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h : a i = d
    · subst d
      exact Submodule.smul_mem _ _ (hB i)
    · rw [(genGood ha hx hy).2.2.1 i h, zero_smul]
      exact Submodule.zero_mem _
  have hz0 : (Z - Y) 0 = 0 := by
    funext i
    simp [Z, Finset.sum_apply, he, Pi.single_apply, mul_ite]
  have h := hk d (Z - Y) (Submodule.sub_mem _ hz hy) hz0
  change Z p - Y p = 0 at h
  change (∑ i, Y 0 i • B i p) = Y p
  simpa only [Z, Finset.sum_apply, Pi.smul_apply] using sub_eq_zero.mp h

end MO
namespace MO
open scoped ContDiff
variable {n : ℕ} {a : Fin n → ℕ}

theorem flowTri (ha : ∀ i, 0 < a i) {d : ℕ} (_hd : 0 < d) {Y : VF n}
    (hY : ContDiff ℝ ∞ Y) (hy : homog a d Y) {F : ℝ → E n → E n}
    (h0 : ∀ x, F 0 x = x) (hF : ∀ t x, HasDerivAt (fun s => F s x) (Y (F t x)) t)
    (t : ℝ) (x : E n) (i : Fin n) (hi : a i ≤ d) : F t x i = x i + t * Y 0 i := by
  let g := fun s : ℝ => F s x i - s * Y 0 i
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h := hasDerivAt_pi.mp (hF s x) i
    have hc : Y (F s x) i = Y 0 i := weightConst ha (contDiff_pi.mp hY i).continuous
      (fun u hu z => hy u hu z i) hi (F s x)
    simpa [g, hc, id] using h.fun_sub ((hasDerivAt_id s).mul_const (Y 0 i))
  have he := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  apply sub_eq_iff_eq_add.mp
  simpa [g, h0 x] using he


theorem lowDepend (ha : ∀ i, 0 < a i) {k : ℕ} {f : E n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : shom a k f) (x y : E n)
    (h : ∀ j, a j ≤ k → x j = y j) : f x = f y := by
  have hz (z : E n) : fderiv ℝ f z (y - x) = 0 := by
    rw [← Finset.univ_sum_single (y - x), map_sum]
    refine Finset.sum_eq_zero ?_
    intro j _
    rcases le_or_gt (a j) k with hj|hj
    · simp [h j hj]
    let Z : VF n := fun _ => Pi.single j ((y-x) j)
    have hZ : homog a (a j) Z := by
      intro t ht w i
      by_cases he : i = j
      · subst i; rfl
      · simp [Z, he]
    exact congrFun ((sder ha hf hf' (Y := Z) contDiff_const hZ).2.2 hj) z
  let path := fun t : ℝ => x + t • (y-x)
  have hp (t : ℝ) : HasDerivAt path (y-x) t := by
    simpa only [one_smul, path] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
  have hg (t : ℝ) : HasDerivAt (f ∘ path) 0 t := by
    have hh := (hf.differentiable (by simp) (path t)).hasFDerivAt.comp_hasDerivAt t (hp t)
    rwa [hz] at hh
  have he := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) 0 1
  simpa [path] using he

private theorem curveLower (ha : ∀ i, 0 < a i) {d : ℕ} (hd : 0 < d) {Y : VF n}
    (hY : ContDiff ℝ ∞ Y) (hy : homog a d Y) {u v : ℝ → E n}
    (hu : ∀ t, HasDerivAt u (Y (u t)) t) (hv : ∀ t, HasDerivAt v (Y (v t)) t)
    (t : ℝ) (i : Fin n) (h : ∀ j, a j < a i → u 0 j = v 0 j) :
    u t i - u 0 i = v t i - v 0 i := by
  suffices key : ∀ k : ℕ, ∀ i, a i < k → (∀ j, a j < a i → u 0 j = v 0 j) →
      ∀ s, u s i - v s i = u 0 i - v 0 i by
    linarith [key (a i + 1) i (by omega) h t]
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi he s
    have hz (r : ℝ) : Y (u r) i = Y (v r) i := by
      apply lowDepend ha (contDiff_pi.mp hY i) (hcoord ha hY hy i)
      intro j hj
      have hi' := ha i
      have hj' : a j < a i := by omega
      have hsub := ih j (by omega) (fun l hl => he l (hl.trans hj')) r
      rw [he j hj', sub_self] at hsub
      exact sub_eq_zero.mp hsub
    have hg (r : ℝ) : HasDerivAt (fun q => u q i - v q i) 0 r := by
      have hm := (hasDerivAt_pi.mp (hu r) i).fun_sub (hasDerivAt_pi.mp (hv r) i)
      simpa only [hz r, sub_self] using hm
    exact is_const_of_deriv_eq_zero (fun r => (hg r).differentiableAt)
      (fun r => (hg r).deriv) s 0

theorem flowLower (ha : ∀ i, 0 < a i) {d : ℕ} (hd : 0 < d) {Y : VF n}
    (hY : ContDiff ℝ ∞ Y) (hy : homog a d Y) {F : ℝ → E n → E n}
    (h0 : ∀ x, F 0 x = x) (hF : ∀ t x, HasDerivAt (fun s => F s x) (Y (F t x)) t)
    (t : ℝ) (x y : E n) (i : Fin n) (h : ∀ j, a j < a i → x j = y j) :
    F t x i - x i = F t y i - y i := by
  simpa only [h0] using curveLower ha hd hY hy (u := fun s => F s x) (v := fun s => F s y)
    (fun s => hF s x) (fun s => hF s y) t i (by simpa only [h0] using h)

theorem flowAdd (ha : ∀ i, 0 < a i) {d : ℕ} (hd : 0 < d) {Y : VF n}
    (hY : ContDiff ℝ ∞ Y) (hy : homog a d Y) {F : ℝ → E n → E n}
    (h0 : ∀ x, F 0 x = x) (hF : ∀ t x, HasDerivAt (fun s => F s x) (Y (F t x)) t)
    (s t : ℝ) (x : E n) : F s (F t x) = F (s+t) x := by
  funext i
  have he := curveLower ha hd hY hy (u := fun r => F r (F t x)) (v := fun r => F (r+t) x)
    (fun r => hF r (F t x)) (fun r => HasDerivAt.comp_add_const r t (hF (r+t) x))
    s i (by simp [h0])
  simpa only [h0, zero_add, sub_left_inj] using he

theorem flowInv (ha : ∀ i, 0 < a i) {d : ℕ} (hd : 0 < d) {Y : VF n}
    (hY : ContDiff ℝ ∞ Y) (hy : homog a d Y) {F : ℝ → E n → E n}
    (h0 : ∀ x, F 0 x = x) (hF : ∀ t x, HasDerivAt (fun s => F s x) (Y (F t x)) t)
    (t : ℝ) (x : E n) : F (-t) (F t x) = x := by
  rw [flowAdd ha hd hY hy h0 hF, neg_add_cancel, h0]

end MO
namespace MO
open scoped ContDiff
variable {n : ℕ} {a : Fin n → ℕ} {k d : ℕ} {Y : VF n} {f : E n → ℝ}

-- A function of weight k only sees the velocity components of weight at most k.
theorem lowVelocity (ha : ∀ i, 0 < a i) (hf : ContDiff ℝ ∞ f)
    (hf' : shom a k f) (x v w : E n) (h : ∀ i, a i ≤ k → v i = w i) :
    fderiv ℝ f x v = fderiv ℝ f x w := by
  rw [← Finset.univ_sum_single v, ← Finset.univ_sum_single w, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i ≤ k
  · rw [h i hi]
  have hz (r : ℝ) : fderiv ℝ f x (Pi.single i r) = 0 := by
    have hh : homog a (a i) (fun _ => Pi.single i r) := by
      intro t _ _ j
      by_cases he : j = i
      · subst j; rfl
      · simp [Pi.single_eq_of_ne he]
    exact congrFun ((sder ha hf hf' contDiff_const hh).2.2 (lt_of_not_ge hi)) x
  rw [hz, hz]

private def PartialPath (a : Fin n → ℕ) (Y : VF n) (k : ℕ) (c : ℝ → E n) : Prop :=
  Differentiable ℝ c ∧ ∀ t i, a i ≤ k → HasDerivAt (fun s => c s i) (Y (c t) i) t

private def Prim (a : Fin n → ℕ) (Y : VF n) (k : ℕ) (f : E n → ℝ) (r : ℕ) : Prop :=
  ∃ P : ℝ × E n → ℝ, ContDiff ℝ ∞ P ∧ (∀ x, P (0,x) = 0) ∧
    ∀ c, PartialPath a Y k c → ∀ t,
      HasDerivAt (fun s => P (s,c 0)) (t^r * f (c t)) t

-- Integration by parts terminates because Y strictly lowers the weight.
private theorem primAux (ha : ∀ i, 0 < a i) (hd : 0 < d) (hY : ContDiff ℝ ∞ Y)
    (hy : homog a d Y) (hf : ContDiff ℝ ∞ f) (hf' : shom a k f) (r : ℕ) :
    Prim a Y k f r := by
  induction k using Nat.strong_induction_on generalizing f r with
  | h k ih =>
    let g := fun x => fderiv ℝ f x (Y x)
    obtain ⟨hg,hg',hz⟩ := sder ha hf hf' hY hy
    have aux (l : ℕ) : Prim a Y k g l := by
      by_cases he : k < d
      · have hz' : g = 0 := hz he
        refine ⟨fun _ => 0, contDiff_const, fun x => rfl, ?_⟩
        intro c _ t
        simpa [hz'] using (hasDerivAt_const t (0 : ℝ))
      obtain ⟨P, hp, hp0, hp'⟩ := ih (k-d) (by omega) hg hg' l
      exact ⟨P, hp, hp0, fun c hc =>
        hp' c ⟨hc.1, fun t i hi => hc.2 t i (le_trans hi (Nat.sub_le k d))⟩⟩
    obtain ⟨Q,hQ,hQ0,hQ'⟩ := aux 0
    obtain ⟨R,hR,hR0,hR'⟩ := aux (r+1)
    refine ⟨fun z => (z.1^(r+1) * (f z.2 + Q z) - R z) / ((r+1:ℕ) : ℝ),
      (((contDiff_fst.pow _).mul ((hf.comp contDiff_snd).add hQ)).sub hR).div_const _,
      fun x => by simp [hR0], ?_⟩
    intro c hc t
    have hq (s : ℝ) : HasDerivAt (fun u => Q (u,c 0)) (g (c s)) s := by
      simpa using hQ' c hc s
    have hfc (s : ℝ) : HasDerivAt (f ∘ c) (g (c s)) s := by
      have hs := (hc.1 s).hasDerivAt
      have he := lowVelocity ha hf hf' (c s) (deriv c s) (Y (c s))
        (fun i hi => (hasDerivAt_pi.mp hs i).unique (hc.2 s i hi))
      change HasDerivAt _ (fderiv ℝ f (c s) (Y (c s))) s
      rw [← he]
      exact ((hf.differentiable (by simp) (c s)).hasFDerivAt).comp_hasDerivAt s hs
    have subd (s : ℝ) : HasDerivAt (fun u => f (c u) - Q (u,c 0)) 0 s := by
      have hu := (hfc s).fun_sub (hq s)
      rw [sub_self] at hu
      exact hu
    have he := is_const_of_deriv_eq_zero (fun s => (subd s).differentiableAt)
      (fun s => (subd s).deriv) t 0
    change f (c t) - Q (t,c 0) = f (c 0) - Q (0,c 0) at he
    rw [hQ0] at he
    have he' : f (c 0) + Q (t,c 0) = f (c t) := by linarith
    have hm := (((hasDerivAt_pow (r+1) t).mul ((hq t).const_add (f (c 0)))).sub
      (hR' c hc t)).div_const ((r+1:ℕ) : ℝ)
    simp only [Nat.add_sub_cancel, he'] at hm
    have arith (A B C D : ℝ) : ((((r+1:ℕ) : ℝ) * A * B + C * D) - C * D) /
        ((r+1:ℕ) : ℝ) = A * B := by
      rw [add_sub_cancel_right]
      field_simp
    rw [arith] at hm
    exact hm

theorem makeFlow (ha : ∀ i, 0 < a i) (hd : 0 < d) (hY : ContDiff ℝ ∞ Y)
    (hy : homog a d Y) :
    ∃ F : ℝ → E n → E n, ContDiff ℝ ∞ (Function.uncurry F) ∧
      (∀ x, F 0 x = x) ∧ ∀ t x, HasDerivAt (fun s => F s x) (Y (F t x)) t := by
  have hp (i : Fin n) := primAux ha hd hY hy (contDiff_pi.mp hY i)
    (hcoord ha hY hy i) 0
  unfold Prim at hp
  choose P hP hP0 hP' using hp
  let F : ℝ → E n → E n := fun t x i => x i + P i (t,x)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    apply contDiff_pi.mpr
    intro i
    exact ((contDiff_apply ℝ ℝ i).comp contDiff_snd).add (hP i)
  have hF0 (x : E n) : F 0 x = x := by ext; simp [F,hP0]
  refine ⟨F,hF,hF0,?_⟩
  intro t x
  have hc : Differentiable ℝ (fun s => F s x) :=
    (hF.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const x))
  have aux (k : ℕ) : PartialPath a Y k (fun s => F s x) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      refine ⟨hc, ?_⟩
      intro s i hi
      have hi' : a i - d < k := by have := ha i; omega
      have h := hP' i (fun u => F u x) (ih _ hi') s
      simp only [hF0, pow_zero, one_mul] at h
      exact h.const_add (x i)
  exact hasDerivAt_pi.mpr fun i => (aux (a i)).2 t i le_rfl

end MO
namespace MO
open scoped ContDiff

theorem flowChain {n : ℕ} {Y : VF n} {F : ℝ → E n → E n}
    (hf : ContDiff ℝ ∞ (Function.uncurry F))
    (hF : ∀ t x, HasDerivAt (fun s => F s x) (Y (F t x)) t)
    {G : VF n} (hg : ContDiff ℝ ∞ G) (i : Fin n) (x v : E n) :
    fderiv ℝ (fun w => F (w i) (G w)) x v =
      (v i) • Y (F (x i) (G x)) + fderiv ℝ (F (x i)) (G x) (fderiv ℝ G x v) := by
  let D := fderiv ℝ (Function.uncurry F) (x i,G x)
  have hD : HasFDerivAt (Function.uncurry F) D (x i,G x) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  have h₁ := hD.comp_hasDerivAt (x i) (f := fun s => (s,G x))
    ((hasDerivAt_id' (x i)).prodMk (hasDerivAt_const (x i) (G x)))
  change HasDerivAt (fun s => F s (G x)) (D (1,0)) (x i) at h₁
  have h₂ := hD.comp (G x) ((hasFDerivAt_const (𝕜 := ℝ) (x i) (G x)).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) (G x)))
  have h₃ := hD.comp x ((hasFDerivAt_apply (𝕜 := ℝ) i x).prodMk
    (hg.differentiable (by simp) x).hasFDerivAt)
  have h₂' (u : E n) : fderiv ℝ (F (x i)) (G x) u = D (0,u) :=
    DFunLike.congr_fun h₂.fderiv u
  have h₃' : fderiv ℝ (fun w => F (w i) (G w)) x v = D (v i,fderiv ℝ G x v) :=
    DFunLike.congr_fun h₃.fderiv v
  rw [h₃', h₂', ← h₁.unique (hF (x i) (G x)), ← map_smul, ← map_add]
  simp

end MO
namespace MO
noncomputable section

def chart {n : ℕ} (F : Fin n → ℝ → E n → E n) (p : E n) : List (Fin n) → VF n
  | [] => fun _ => p
  | i :: l => fun x => F i (x i) (chart F p l x)

theorem chartSmooth {n : ℕ} {F : Fin n → ℝ → E n → E n}
    (hf : ∀ i, ContDiff ℝ ∞ (Function.uncurry (F i))) (p : E n) (l : List (Fin n)) :
    ContDiff ℝ ∞ (chart F p l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    exact (hf i).comp ((contDiff_apply ℝ ℝ i).prodMk ih)

theorem chartInv {n : ℕ} {a : Fin n → ℕ} {F : Fin n → ℝ → E n → E n}
    (hf : ∀ i, ContDiff ℝ ∞ (Function.uncurry (F i)))
    (h0 : ∀ i x, F i 0 x = x)
    (ht : ∀ i t x j, a j ≤ a i → F i t x j = x j + t * (Pi.single i (1:ℝ) : E n) j)
    (hl : ∀ i t x y j, (∀ k, a k < a j → x k = y k) → F i t x j - x j = F i t y j - y j)
    (p : E n) : ∃ e : E n ≃ E n, (∀ x, e x = chart F p Finset.univ.toList x) ∧
      e 0 = p ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  have hzero : ∀ l, chart F p l 0 = p := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [chart, Pi.zero_apply, h0, ih]
  have hd : ∀ l : List (Fin n), l.Nodup → ∀ (x y : E n) (j : Fin n),
      (∀ k, a k < a j → x k = y k) →
      chart F p l x j - chart F p l y j = if j ∈ l then x j - y j else 0 := by
    intro l
    induction l with
    | nil => intros; simp [chart]
    | cons i l ih =>
      intro hn x y j h
      obtain ⟨hi,hn'⟩ := List.nodup_cons.mp hn
      have he := ih hn' x y j h
      simp only [chart, List.mem_cons]
      by_cases hij : j = i
      · subst j
        rw [ht _ _ _ _ le_rfl, ht _ _ _ _ le_rfl]
        simp [hi, sub_eq_zero] at he
        simp [he]
      · simp only [hij, false_or]
        rcases le_or_gt (a j) (a i) with hj | hj
        · rw [ht _ _ _ _ hj, ht _ _ _ _ hj]
          simpa [hij] using he
        · have hk : ∀ k, a k < a j → chart F p l x k = chart F p l y k := by
            intro k hk
            have h' := ih hn' x y k (fun m hm => h m (hm.trans hk))
            simpa [h k hk, sub_eq_zero] using h'
          rw [h i hj]
          have hs := hl i (y i) _ _ j hk
          linarith only [he,hs]
  have hs := chartSmooth hf p Finset.univ.toList
  obtain ⟨e,he,hi⟩ := triInv (a := a) hs (by
    intro x y i h
    have he := hd _ Finset.univ.nodup_toList x y i h
    simp only [Finset.mem_toList, Finset.mem_univ, if_true] at he
    linarith only [he])
  exact ⟨e, he, (he 0).trans (hzero _), (funext he).symm ▸ hs, hi⟩

end
end MO
namespace MO
private theorem chartCancel {n : ℕ} (P : E n ≃ E n)
    (hP : ContDiff ℝ ∞ P) (hPi : ContDiff ℝ ∞ P.symm) (x v : E n) :
    fderiv ℝ P (P.symm x) (fderiv ℝ P.symm x v) = v := by
  have h := fderiv_comp x (hP.differentiable (by simp) (P.symm x)) (hPi.differentiable (by simp) x)
  rw [show (P ∘ P.symm) = id from funext P.apply_symm_apply, fderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

theorem finishChart {n m : ℕ} {X : Fin m → VF n} {p q : E n} (P Q : E n ≃ E n)
    (hp : P 0 = p) (hq : Q 0 = q) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hPi : ContDiff ℝ ∞ P.symm) (hQi : ContDiff ℝ ∞ Q.symm)
    (h : ∀ x, ∃ A : E n →L[ℝ] E n, (∀ j, A (X j (P x)) = X j (Q x)) ∧
      ∀ v, A (fderiv ℝ P x v) = fderiv ℝ Q x v) :
    ∃ T : E n ≃ E n, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ T.symm ∧ T p = q ∧
      ∀ j x, fderiv ℝ T x (X j x) = X j (T x) := by
  refine ⟨P.symm.trans Q, hQ.comp hPi, hP.comp hQi, ?_, ?_⟩
  · change Q (P.symm p) = q
    rw [← hp, P.symm_apply_apply, hq]
  intro j x
  obtain ⟨A,ha,hv⟩ := h (P.symm x)
  change fderiv ℝ (Q ∘ P.symm) x (X j x) = X j (Q (P.symm x))
  rw [fderiv_comp x (hQ.differentiable (by simp) _) (hPi.differentiable (by simp) x),
    ContinuousLinearMap.comp_apply, ← hv, chartCancel P hP hPi, ← ha, P.apply_symm_apply]

theorem combine {n m : ℕ} {X : Fin m → VF n} {p q : E n} (P Q : E n ≃ E n)
    (hp : P 0 = p) (hq : Q 0 = q) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hPi : ContDiff ℝ ∞ P.symm) (hQi : ContDiff ℝ ∞ Q.symm)
    (h : ∀ j x, fderiv ℝ P x (X j x) = X j (P x))
    (g : ∀ j x, fderiv ℝ Q x (X j x) = X j (Q x)) :
    ∃ T : E n ≃ E n, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ T.symm ∧ T p = q ∧
      ∀ j x, fderiv ℝ T x (X j x) = X j (T x) := by
  refine finishChart (X := X) P Q hp hq hP hQ hPi hQi ?_
  intro x
  have hc (v : E n) : fderiv ℝ P.symm (P x) (fderiv ℝ P x v) = v :=
    chartCancel P.symm hPi hP x v
  refine ⟨(fderiv ℝ Q x).comp (fderiv ℝ P.symm (P x)), ?_, ?_⟩
  · intro j
    rw [ContinuousLinearMap.comp_apply, ← h, hc, g]
  · intro v
    rw [ContinuousLinearMap.comp_apply, hc]

end MO
namespace MO
open VectorField
variable {n m : ℕ}

def back (F : ℝ → E n → E n) (Z : VF n) (x : E n) (t : ℝ) :=
  fderiv ℝ (F (-t)) (F t x) (Z (F t x))

-- Differentiate the transported field on spacetime. The inverse flow
-- is a first integral of (1,Y), so only the commutator survives.
set_option maxHeartbeats 800000 in
theorem backDer {Y Z : VF n} {F : ℝ → E n → E n}
    (hy : ContDiff ℝ ∞ Y) (hz : ContDiff ℝ ∞ Z)
    (hf : ContDiff ℝ ∞ (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x)
    (add : ∀ s t x, F s (F t x) = F (s+t) x)
    (vel : ∀ t x, HasDerivAt (fun s => F s x) (Y (F t x)) t)
    (x : E n) (t : ℝ) :
    HasDerivAt (back F Z x) (back F (lieBracket ℝ Y Z) x t) t := by
  let H : ℝ × E n → E n := fun z => F (-z.1) z.2
  let A : ℝ × E n → ℝ × E n := fun z => (1, Y z.2)
  let B : ℝ × E n → ℝ × E n := fun z => (0, Z z.2)
  have hH : ContDiff ℝ ∞ H := hf.comp (contDiff_fst.neg.prodMk contDiff_snd)
  have hA : ContDiff ℝ ∞ A := contDiff_const.prodMk (hy.comp contDiff_snd)
  have hB : ContDiff ℝ ∞ B := contDiff_const.prodMk (hz.comp contDiff_snd)
  have da : (fun z => fderiv ℝ H z (A z)) = fun _ => 0 := by
    funext z
    let c := fun u : ℝ => (z.1 + u, F u z.2)
    have c0 : c 0 = z := by
      have hzero : F 0 z.2 = z.2 := by
        exact h0 z.2
      simp [c, hzero]
    have dc : HasDerivAt c (A z) 0 := by
      simpa [A, c, h0, id] using ((hasDerivAt_id (0:ℝ)).const_add z.1).prodMk (vel 0 z.2)
    have hc := ((hH.differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 dc).deriv
    have eq : H ∘ c = fun _ => F (-z.1) z.2 := by
      funext u
      change F (-(z.1+u)) (F u z.2) = _
      rw [add, show -(z.1+u)+u = -z.1 by ring]
    rw [eq, c0, deriv_const] at hc
    exact hc.symm
  have ds (z : ℝ × E n) (v : E n) :
      fderiv ℝ H z (0,v) = fderiv ℝ (F (-z.1)) z.2 v := by
    let g : E n → ℝ × E n := fun w => (z.1,w)
    have dg := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2)
    have e := ((hH.differentiable (by simp) z).hasFDerivAt.comp z.2 dg).fderiv
    exact (DFunLike.congr_fun e v).symm
  have br (z : ℝ × E n) : lieBracket ℝ A B z = (0, lieBracket ℝ Y Z z.2) := by
    have db := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) z).prodMk
      (((hz.differentiable (by simp) z.2).hasFDerivAt).comp z (hasFDerivAt_snd (𝕜 := ℝ)))
    have de := (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) z).prodMk
      (((hy.differentiable (by simp) z.2).hasFDerivAt).comp z (hasFDerivAt_snd (𝕜 := ℝ)))
    change HasFDerivAt B _ z at db
    change HasFDerivAt A _ z at de
    rw [lieBracket, db.fderiv, de.fderiv]
    ext <;> simp [A,B,lieBracket]
  let G := fun z => fderiv ℝ H z (B z)
  have hg : ContDiff ℝ ∞ G := (hH.fderiv_right (m := ∞) (by simp)).clm_apply hB
  let c := fun u : ℝ => (u, F u x)
  have dc : HasDerivAt c (A (c t)) t := (hasDerivAt_id t).prodMk (vel t x)
  have d := (hg.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t dc
  have e := fderiv_apply_lieBracket (hH.contDiffAt (x := c t)) (by simp; exact le_of_lt (by decide))
    (hB.differentiable (by simp) _) (hA.differentiable (by simp) _)
  rw [da, fderiv_const_apply, zero_apply, sub_zero, br, ds] at e
  have eg : G ∘ c = back F Z x := funext fun u => ds (c u) (Z (F u x))
  rw [eg] at d
  change back F (lieBracket ℝ Y Z) x t = fderiv ℝ G (c t) (A (c t)) at e
  rw [e]
  exact d

def agrees (X : Fin m → VF n) (A : E n →L[ℝ] E n) (p q : E n) :=
  ∀ d Z, Gen X d Z → A (Z p) = Z q

variable {X : Fin m → VF n} {a : Fin n → ℕ}
set_option maxHeartbeats 800000 in
theorem backAgree (ha : ∀ i, 0 < a i)
    (hx : ∀ j, ContDiff ℝ ∞ (X j) ∧ homog a 1 (X j))
    {e : ℕ} (he : 0 < e) {Y : VF n} (hy : Gen X e Y) {F : ℝ → E n → E n}
    (hf : ContDiff ℝ ∞ (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (vel : ∀ t x, HasDerivAt (fun s => F s x) (Y (F t x)) t)
    {p q : E n} {A : E n →L[ℝ] E n} (h : agrees X A p q)
    (d : ℕ) (Z : VF n) (hz : Gen X d Z) (t : ℝ) :
    A (back F Z p t) = back F Z q t := by
  let N := Finset.univ.sup a
  have aux : ∀ r d : ℕ, N < d+r → ∀ Z, Gen X d Z → ∀ t,
      A (back F Z p t) = back F Z q t := by
    intro r
    induction r with
    | zero =>
      intro k hk W hw t
      have w0 : W = 0 := by
        funext x i
        have hi : a i ≤ N := Finset.le_sup (f := a) (Finset.mem_univ i)
        rw [(genGood ha hx hw).2.2.2 x i (by omega), (genGood ha hx hw).2.2.1 i (by omega)]
        rfl
      simp [back,w0]
    | succ r ih =>
      intro k hk W hw t
      obtain ⟨ys,yh,_⟩ := genGood ha hx hy
      have ad := flowAdd ha he ys yh h0 vel
      have D := backDer ys (genGood ha hx hw).1 hf h0 ad vel
      let g := fun u => A (back F W p u) - back F W q u
      have dg : ∀ u, HasDerivAt g 0 u := by
        intro u
        have dd := (A.hasFDerivAt.comp_hasDerivAt u (D p u)).fun_sub (D q u)
        rw [ih (e+k) (by omega) _ (Gen.br hy hw) u, sub_self] at dd
        exact dd
      have eq := is_const_of_deriv_eq_zero (fun u => (dg u).differentiableAt)
        (fun u => (dg u).deriv) t 0
      have z : F 0 = id := funext h0
      apply sub_eq_zero.mp
      change g t = 0
      rw [eq]
      simp [g,back,z,h k W hw]
  exact aux (N+1) d (by omega) Z hz t
end MO
namespace MO
variable {n m : ℕ} {X : Fin m → VF n} {a : Fin n → ℕ}

set_option maxHeartbeats 800000 in
theorem cancelD {F : ℝ → E n → E n}
    (hf : ContDiff ℝ ∞ (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (ad : ∀ s t x, F s (F t x) = F (s+t) x)
    (s t : ℝ) (h : s+t = 0) (x v : E n) :
    fderiv ℝ (F s) (F t x) (fderiv ℝ (F t) x v) = v := by
  have df (r : ℝ) : Differentiable ℝ (F r) := by
    have e : ContDiff ℝ ∞ (F r) := hf.comp ((contDiff_const (c := r)).prodMk contDiff_id)
    exact e.differentiable (by simp)
  have e : F s ∘ F t = id := funext fun y => by simp [Function.comp, ad, h, h0]
  have d := fderiv_comp x (df s (F t x)) (df t x)
  rw [e, fderiv_id] at d
  exact (DFunLike.congr_fun d v).symm

set_option maxHeartbeats 800000 in
theorem chartAgree (ha : ∀ i, 0 < a i)
    (hx : ∀ j, ContDiff ℝ ∞ (X j) ∧ homog a 1 (X j))
    {Y : Fin n → VF n} (hy : ∀ i, Gen X (a i) (Y i))
    {F : Fin n → ℝ → E n → E n} (hf : ∀ i, ContDiff ℝ ∞ (Function.uncurry (F i)))
    (h0 : ∀ i x, F i 0 x = x)
    (vel : ∀ i t x, HasDerivAt (fun s => F i s x) (Y i (F i t x)) t)
    {p : E n} {A : E n →L[ℝ] E n} (h : agrees X A 0 p)
    (l : List (Fin n)) (x : E n) :
    ∃ B : E n →L[ℝ] E n, agrees X B (chart F 0 l x) (chart F p l x) ∧
      ∀ v, B (fderiv ℝ (chart F 0 l) x v) = fderiv ℝ (chart F p l) x v := by
  induction l with
  | nil => exact ⟨A,h,fun v => by simp [chart]⟩
  | cons i l ih =>
    obtain ⟨C,hc,dc⟩ := ih
    let u := chart F 0 l x
    let w := chart F p l x
    let t := x i
    let D := fderiv ℝ (F i t) w
    let B := D.comp (C.comp (fderiv ℝ (F i (-t)) (F i t u)))
    obtain ⟨hs,hh,_⟩ := genGood ha hx (hy i)
    have ad := flowAdd ha (ha i) hs hh (h0 i) (vel i)
    have hb : agrees X B (F i t u) (F i t w) := by
      intro d Z hz
      change D (C (back (F i) Z u t)) = _
      rw [backAgree ha hx (ha i) (hy i) (hf i) (h0 i) (vel i) hc d Z hz t]
      have e := cancelD (hf i) (h0 i) ad t (-t) (add_neg_cancel _) (F i t w) (Z (F i t w))
      rw [flowInv ha (ha i) hs hh (h0 i) (vel i) t w] at e
      exact e
    refine ⟨B,hb,?_⟩
    intro v
    simp only [chart,flowChain (hf i) (vel i) (chartSmooth hf _ l), map_add, map_smul]
    apply congrArg₂ (· + ·)
    · exact congrArg (fun z => v i • z) (hb _ _ (hy i))
    · change D (C (fderiv ℝ (F i (-t)) (F i t u) (fderiv ℝ (F i t) u
        (fderiv ℝ (chart F 0 l) x v)))) = _
      rw [cancelD (hf i) (h0 i) ad (-t) t (neg_add_cancel _) u, dc]
end MO

open MO
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_497228.main := by
  intro n m _ a ha _ _ X hx _ ht p q hp hq
  have move (b : E n) (hb : maximal a (words X) b) :
      ∃ T : E n ≃ E n, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ T.symm ∧ T 0 = b ∧
        ∀ j x, fderiv ℝ T x (X j x) = X j (T x) := by
    obtain ⟨frame,A,hA⟩ := initial ha hx ht b hb
    choose Y hy ey using frame
    have good := fun i => genGood ha hx (hy i)
    choose F hf h0 vel using fun i =>
      makeFlow ha (ha i) (good i).1 (good i).2.1
    have tri (i : Fin n) (t : ℝ) (x : E n) (j : Fin n) (hj : a j ≤ a i) :
        F i t x j = x j + t * (Pi.single i (1:ℝ) : E n) j := by
      rw [flowTri ha (ha i) (good i).1 (good i).2.1 (h0 i) (vel i) t x j hj, ey i]
    have ci := chartInv (a := a) hf h0 tri
      (fun i => flowLower ha (ha i) (good i).1 (good i).2.1 (h0 i) (vel i))
    obtain ⟨P,eP,p0,sP,iP⟩ := ci 0
    obtain ⟨Q,eQ,q0,sQ,iQ⟩ := ci b
    refine finishChart (X := X) P Q p0 q0 sP sQ iP iQ ?_
    intro x
    obtain ⟨B,hB,dB⟩ := chartAgree ha hx hy hf h0 vel (p := b) (A := A) hA Finset.univ.toList x
    rw [show (P : VF n) = _ from funext eP, show (Q : VF n) = _ from funext eQ]
    exact ⟨B,fun j => hB _ _ (Gen.base j),dB⟩
  obtain ⟨P,sP,iP,p0,hP⟩ := move p hp
  obtain ⟨Q,sQ,iQ,q0,hQ⟩ := move q hq
  exact combine (X := X) P Q p0 q0 sP sQ iP iQ hP hQ
