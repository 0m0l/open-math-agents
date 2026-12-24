import OMAStatements.S_mo_440009

open OMA.S_mo_440009 AffineMO

namespace OMA.P_mo_440009

variable {L W : Type} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup W] [Module ℂ W]
variable {n : ℕ} (G : Affine L n)

def project : L →ₗ[ℂ] L :=
  LinearMap.id - G.degree.smulRight (G.h none)

theorem project_apply (y : L) : project G y = y - G.degree y • G.h none := rfl

theorem project_lie (x y : L) : project G ⁅x,y⁆ = ⁅x,y⁆ := by
  simp [project_apply, G.derived]

def splitAction : Action L L where
  act :=
    { toFun := fun x => ((adj L).act x).comp (project G)
      map_add' := by intro x y; ext v; exact add_lie x y (project G v)
      map_smul' := by intro c x; ext v; exact smul_lie c x (project G v) }
  jac := by
    intro x y v
    change ⁅⁅x,y⁆, project G v⁆ =
      ⁅x,project G ⁅y,project G v⁆⁆ - ⁅y,project G ⁅x,project G v⁆⁆
    simp only [project_lie, lie_lie]

theorem split_h (i : Option (Fin n)) (v : L) :
    (splitAction G).act (G.h i) v = (adj L).act (G.h i) v := by
  change ⁅G.h i, project G v⁆ = ⁅G.h i,v⁆
  rw [project_apply, lie_sub, lie_smul, G.hh, smul_zero, sub_zero]

theorem split_wt (μ : Option (Fin n) → ℂ) :
    wt G.h (splitAction G) μ = wt G.h (adj L) μ := by
  ext v
  change (∀ i, (splitAction G).act (G.h i) v = μ i • v) ↔ _
  simp only [split_h]
  rfl

def deriv (a : L) : LieDerivation ℂ L L where
  toLinearMap := (adj L).act a
  leibniz' := by
    intro x y
    change ⁅a,⁅x,y⁆⁆ = ⁅x,⁅a,y⁆⁆ - ⁅y,⁅a,x⁆⁆
    rw [sub_eq_add_neg, lie_skew, add_comm, leibniz_lie]

theorem killsLater {D : LieDerivation ℂ L L} {x : L} {k m : ℕ}
    (hk : D^[k] x = 0) (hm : k ≤ m) : D^[m] x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, Function.iterate_add_apply, hk]
  clear hm
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem killsGenerated (D : LieDerivation ℂ L L)
    (hh : ∀ i, ∃ k, D^[k] (G.h i) = 0)
    (he : ∀ i, ∃ k, D^[k] (G.e i) = 0)
    (hf : ∀ i, ∃ k, D^[k] (G.f i) = 0) (x : L) : ∃ k, D^[k] x = 0 := by
  have hadd (k : ℕ) (x y : L) : D^[k] (x+y) = D^[k] x + D^[k] y := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]
  have hsmul (k : ℕ) (c : ℂ) (x : L) : D^[k] (c • x) = c • D^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, map_smul]
  refine G.generated (fun x => ∃ k, D^[k] x = 0) ⟨0,rfl⟩ hh he hf ?_ ?_ ?_ x
  · rintro x y ⟨k,hk⟩ ⟨m,hm⟩
    exact ⟨max k m, by rw [hadd, killsLater hk (le_max_left _ _),
      killsLater hm (le_max_right _ _), add_zero]⟩
  · rintro c x ⟨k,hk⟩
    exact ⟨k, by rw [hsmul, hk, smul_zero]⟩
  · rintro x y ⟨k,hk⟩ ⟨m,hm⟩
    refine ⟨k+m, ?_⟩
    rw [D.iterate_apply_lie]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hij
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : k ≤ i
    · simp [killsLater hk hi]
    · have hj : m ≤ j := by omega
      simp [killsLater hm hj]

theorem killsSimple (a : L)
    (x : L) (hx : ∃ c : ℂ, ⁅a,x⁆ = c • a) :
    (deriv a)^[2] x = 0 := by
  obtain ⟨c,hc⟩ := hx
  change ⁅a,⁅a,x⁆⁆ = 0
  rw [hc, lie_smul, lie_self, smul_zero]

theorem eCartan (i : Fin n) (j : Option (Fin n)) :
    ∃ c : ℂ, ⁅G.e i,G.h j⁆ = c • G.e i := by
  rw [← lie_skew (x := G.e i)]
  cases j with
  | none => exact ⟨-1, by rw [G.de, neg_one_smul]⟩
  | some j => exact ⟨-(G.A j i : ℂ), by rw [G.he, neg_smul]⟩

theorem fCartan (i : Fin n) (j : Option (Fin n)) :
    ∃ c : ℂ, ⁅G.f i,G.h j⁆ = c • G.f i := by
  rw [← lie_skew (x := G.f i)]
  cases j with
  | none => exact ⟨1, by rw [G.df, neg_neg, one_smul]⟩
  | some j => exact ⟨(G.A j i : ℂ), by rw [G.hf, neg_smul, neg_neg]⟩

theorem eNil (i : Fin n) (x : L) : ∃ k, (deriv (G.e i))^[k] x = 0 := by
  refine killsGenerated G (deriv (G.e i))
    (fun j => ⟨2, killsSimple (G.e i) _ (eCartan G i j)⟩) ?_ ?_ x
  · intro j
    by_cases h : i = j
    · subst j
      exact ⟨1, lie_self _⟩
    · exact ⟨_, G.serreE i j h⟩
  · intro j
    by_cases h : i = j
    · subst j
      refine ⟨3, ?_⟩
      change (deriv (G.e i))^[2] ⁅G.e i,G.f i⁆ = 0
      rw [G.ef]
      exact killsSimple (G.e i) _ (eCartan G i (some i))
    · exact ⟨1, G.cross i j h⟩

theorem fNil (i : Fin n) (x : L) : ∃ k, (deriv (G.f i))^[k] x = 0 := by
  refine killsGenerated G (deriv (G.f i))
    (fun j => ⟨2, killsSimple (G.f i) _ (fCartan G i j)⟩) ?_ ?_ x
  · intro j
    by_cases h : i = j
    · subst j
      refine ⟨3, ?_⟩
      change ⁅G.f i,⁅G.f i,⁅G.f i,G.e i⁆⁆⁆ = 0
      rw [← lie_skew (x := G.f i) (y := G.e i), G.ef, lie_neg, lie_neg]
      have hz := killsSimple (G.f i) _ (fCartan G i (some i))
      change ⁅G.f i,⁅G.f i,G.h (some i)⁆⁆ = 0 at hz
      rw [hz, neg_zero]
    · refine ⟨1, ?_⟩
      change ⁅G.f i,G.e j⁆ = 0
      rw [← lie_skew (x := G.f i), G.cross j i (Ne.symm h), neg_zero]
  · intro j
    by_cases h : i = j
    · subst j
      exact ⟨1, lie_self _⟩
    · exact ⟨_, G.serreF i j h⟩

theorem splitNil (a : L) (ha : ∀ x, ∃ k, (deriv a)^[k] x = 0) (v : L) :
    ∃ k, ((splitAction G).act a)^[k] v = 0 := by
  have hs : Function.Semiconj (project G) ((splitAction G).act a) (deriv a) :=
    fun x => project_lie G a (project G x)
  obtain ⟨k,hk⟩ := ha (project G v)
  refine ⟨k+1, ?_⟩
  rw [Function.iterate_succ_apply']
  change ⁅a,project G (((splitAction G).act a)^[k] v)⁆ = 0
  rw [hs.iterate_right k v, hk, lie_zero]

theorem centralDegree (x : L) (hx : ∀ a : L, ⁅a,x⁆ = 0) : G.degree x = 0 := by
  obtain ⟨a,b,rfl⟩ := G.gradeZero x (hx (G.h none))
  have hzero (j : Fin n) : a + ∑ i, b i * (G.A i j : ℂ) = 0 := by
    have he : G.e j ≠ 0 := by
      intro h
      have hh := G.ef j
      rw [h, zero_lie] at hh
      exact G.basisH.ne_zero (some j) hh.symm
    have h := hx (G.e j)
    rw [← lie_skew (x := G.e j), neg_eq_zero, add_lie, smul_lie, G.de, sum_lie] at h
    simp only [smul_lie, G.he, smul_smul, ← Finset.sum_smul, ← add_smul] at h
    exact (smul_eq_zero.mp h).resolve_right he
  have hsum : (∑ j, (G.marks j : ℂ)) * a = 0 := by
    calc
      _ = ∑ j, (G.marks j : ℂ) * (a + ∑ i, b i * (G.A i j : ℂ)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm (f := fun j i => (G.marks j : ℂ) * (b i * (G.A i j : ℂ)))]
        have hn (i : Fin n) : (∑ j, (G.A i j : ℂ) * (G.marks j : ℂ)) = 0 := by
          exact_mod_cast G.null i
        have hz (i : Fin n) : (∑ j, (G.marks j : ℂ) * (b i * (G.A i j : ℂ))) = 0 := by
          calc
            _ = ∑ j, b i * ((G.A i j : ℂ) * (G.marks j : ℂ)) :=
              Finset.sum_congr rfl (fun _ _ => by ring)
            _ = 0 := by rw [← Finset.mul_sum, hn, mul_zero]
        simp [hz]
      _ = 0 := by simp [hzero]
  have ht : (∑ j, (G.marks j : ℂ)) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt G.total)
  have ha := (mul_eq_zero.mp hsum).resolve_left ht
  have hd (i : Fin n) : G.degree (G.h (some i)) = 0 := by
    rw [← G.ef i, G.derived]
  simp [ha, hd]

theorem splitNotIso : ¬ isoAdj (splitAction G) := by
  rintro ⟨T,hT⟩
  let x := T.symm (G.h none)
  have hTx : T x = G.h none := T.apply_symm_apply _
  have hx : ∀ a : L, ⁅a,x⁆ = 0 := by
    intro a
    apply T.injective
    rw [hT, hTx, map_zero]
    change ⁅a,project G (G.h none)⁆ = 0
    simp [project_apply, G.degreeD]
  let q := G.degree.comp T.toLinearMap
  have hq (a b : L) : q ⁅a,b⁆ = 0 := by
    change G.degree (T ⁅a,b⁆) = 0
    rw [hT]
    exact G.derived a (project G (T b))
  have hde (i : Fin n) : q (G.e i) = 0 ∧ G.degree (G.e i) = 0 := by
    rw [← G.de i]
    exact ⟨hq _ _, G.derived _ _⟩
  have hdf (i : Fin n) : q (G.f i) = 0 ∧ G.degree (G.f i) = 0 := by
    have hh := hq (G.h none) (G.f i)
    have hd := G.derived (G.h none) (G.f i)
    simpa [G.df] using And.intro hh hd
  have hf : ∀ y, q y = G.degree y * q (G.h none) := by
    refine G.generated _ (by simp) ?_ (fun i => by simp [(hde i).1,(hde i).2])
      (fun i => by simp [(hdf i).1,(hdf i).2]) ?_ ?_ ?_
    · intro i
      cases i with
      | none => simp [G.degreeD]
      | some i => simp [← G.ef i, hq, G.derived]
    · intro u v hu hv
      simp [hu, hv, add_mul]
    · intro c u hu
      simp [hu, mul_assoc]
    · intros
      simp [hq, G.derived]
  have hz := hf x
  rw [centralDegree G x hx, zero_mul] at hz
  change G.degree (T x) = 0 at hz
  rw [hTx, G.degreeD] at hz
  exact one_ne_zero hz

theorem liftWord {R : Action L W} {d : L} {v : W} {k : ℕ} {x : L} {w : W}
    (H : Words R d v k x w) : Words R d v (k+1) x w := by
  induction H with
  | gen k => exact .gen _
  | zero k => exact .zero _
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | scale c _ ih => exact .scale c ih
  | step a _ ih => exact .step a ih

theorem cover (R : Action L W) (v : W) (x : L) :
    ∃ w, Words R (G.h none) v 2 x w := by
  let S : Submodule ℂ L :=
    { carrier := {x | ∃ w, Words R (G.h none) v 2 x w}
      zero_mem' := ⟨0,.zero _⟩
      add_mem' := by rintro x y ⟨u,hu⟩ ⟨w,hw⟩; exact ⟨_,.add hu hw⟩
      smul_mem' := by rintro c x ⟨w,hw⟩; exact ⟨_,.scale c hw⟩ }
  have hh (i : Fin n) : G.h (some i) ∈ S := by
    have hf : Words R (G.h none) v 1 (G.f i) (R.act (G.f i) v) := by
      have hs : ⁅G.f i,G.h none⁆ = G.f i := by rw [← lie_skew (x := G.f i), G.df, neg_neg]
      simpa only [hs] using (Words.step (G.f i) (Words.gen (R := R) (d := G.h none) (v := v) 0))
    exact ⟨_, G.ef i ▸ Words.step (G.e i) hf⟩
  have hall : (⨆ μ, wt G.h (adj L) μ) ≤ S := by
    apply iSup_le
    intro μ y hy
    have h : ⁅G.h none,y⁆ = μ none • y := hy none
    by_cases hμ : μ none = 0
    · rw [hμ, zero_smul] at h
      obtain ⟨a,b,rfl⟩ := G.gradeZero y h
      exact S.add_mem (S.smul_mem a ⟨_,.gen _⟩)
        (S.sum_mem (fun i _ => S.smul_mem (b i) (hh i)))
    · have h' : ⁅y,G.h none⁆ = (-μ none) • y := by
        rw [← lie_skew (x := y), h, neg_smul]
      have hw := Words.scale (-μ none)⁻¹
        (Words.step y (Words.gen (R := R) (d := G.h none) (v := v) 1))
      rw [h', smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hμ), one_smul] at hw
      exact ⟨_,hw⟩
  rw [G.roots.1] at hall
  exact hall Submodule.mem_top

theorem evalWord {R : Action L W} {d : L} {v : W} {k : ℕ} {x : L} {w : W}
    (H : Words R d v k x w) (T : L →ₗ[ℂ] W) (hT : T d = v)
    (hL : ∀ x y, T ⁅x,y⁆ = R.act x (T y)) : T x = w := by
  induction H with
  | gen => exact hT
  | zero => exact map_zero _
  | add _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
  | scale c _ ih => rw [map_smul, ih]
  | step a _ ih => rw [hL, ih]

theorem presentation : smallPresentation (G.h none) := by
  classical
  intro W _ _ R
  have universal (v : W) :
      (∀ w, Words R (G.h none) v 3 0 w → w = 0) ↔
      ∃! T : L →ₗ[ℂ] W, T (G.h none) = v ∧ ∀ x y, T ⁅x,y⁆ = R.act x (T y) := by
    constructor
    · intro hv
      have eq {x : L} {u w : W}
          (hu : Words R (G.h none) v 3 x u) (hw : Words R (G.h none) v 3 x w) : u = w := by
        have h := Words.add hu (Words.scale (-1 : ℂ) hw)
        rw [neg_one_smul, neg_one_smul, add_neg_cancel] at h
        exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hv _ h)
      let t : L → W := fun x => (cover G R v x).choose
      have ht (x : L) : Words R (G.h none) v 2 x (t x) := (cover G R v x).choose_spec
      let T : L →ₗ[ℂ] W :=
        { toFun := t
          map_add' := fun x y => eq (liftWord (ht (x+y))) (.add (liftWord (ht x)) (liftWord (ht y)))
          map_smul' := fun c x => eq (liftWord (ht (c • x))) (.scale c (liftWord (ht x))) }
      have hT : T (G.h none) = v := eq (liftWord (ht _)) (.gen _)
      have hL (x y : L) : T ⁅x,y⁆ = R.act x (T y) :=
        eq (liftWord (ht _)) (.step x (ht y))
      exact ⟨T, ⟨hT,hL⟩, fun U hU => LinearMap.ext fun x =>
        evalWord (ht x) U hU.1 hU.2⟩
    · rintro ⟨T,⟨hT,hL⟩,_⟩ w hw
      simpa only [map_zero] using (evalWord hw T hT hL).symm
  refine ⟨universal,?_⟩
  · constructor
    · rintro ⟨T,hT⟩
      refine ⟨T (G.h none), ?_, ?_⟩
      · intro w
        obtain ⟨x,hx⟩ := T.surjective w
        obtain ⟨u,hu⟩ := cover G R (T (G.h none)) x
        have hwu : w = u := hx.symm.trans (evalWord hu T.toLinearMap rfl hT)
        exact ⟨x, hwu.symm ▸ hu⟩
      · intro x w hw
        have he : T x = w := evalWord hw T.toLinearMap rfl hT
        rw [← he, map_eq_zero_iff T T.injective]
    · rintro ⟨v,hs,hk⟩
      have hv (w : W) (hw : Words R (G.h none) v 3 0 w) : w = 0 := (hk _ _ hw).mp rfl
      obtain ⟨T,⟨hT,hL⟩,_⟩ := (universal v).mp hv
      have hbij : Function.Bijective T := by
        refine ⟨(LinearMap.ker_eq_bot.mp ?_), ?_⟩
        · rw [LinearMap.ker_eq_bot']
          intro x hx
          obtain ⟨w,hw⟩ := cover G R v x
          exact (hk _ _ (liftWord hw)).mpr ((evalWord hw T hT hL).symm.trans hx)
        · intro w
          obtain ⟨x,hx⟩ := hs w
          exact ⟨x,evalWord hx T hT hL⟩
      exact ⟨LinearEquiv.ofBijective T hbij, hL⟩

end OMA.P_mo_440009

open OMA.P_mo_440009 in
theorem OMA.solution : type_of% @OMA.S_mo_440009.main := by
  intro L _ _ n G
  refine ⟨⟨splitAction G, ⟨?_,?_⟩, ?_, splitNotIso G⟩, presentation G⟩
  · refine ⟨?_, fun μ => ?_⟩
    · simpa only [split_wt] using G.roots.1
    · rw [split_wt]
      exact G.roots.2 μ
  · exact fun i v => ⟨splitNil G _ (eNil G i) v, splitNil G _ (fNil G i) v⟩
  · intro μ
    rw [split_wt]
