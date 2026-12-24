import OMAStatements.S_mo_135115
import Mathlib

theorem OMA.W2320.key135 {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {N : Type} [AddCommGroup N] [Module K N]
    (f : MultilinearMap K M N) (J : ∀ i, Submodule K (M i)) (P : Submodule K N)
    (hf : ∀ v i, v i ∈ J i → f v ∈ P) (v w : ∀ i, M i) (h : ∀ i, v i - w i ∈ J i) :
    f v - f w ∈ P := by
  suffices H : ∀ t : Finset ι, ∀ v : ∀ i, M i, (∀ i, i ∉ t → v i = w i) →
      (∀ i, v i - w i ∈ J i) → f v - f w ∈ P by
    exact H Finset.univ v (fun i hi => absurd (Finset.mem_univ i) hi) h
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro v hv _
    have : v = w := funext fun i => hv i (Finset.notMem_empty i)
    subst this; simp
  | insert a t ha ih =>
    intro v hv hJ
    set v' := Function.update v a (w a) with hv'
    have h1 : f v - f v' ∈ P := by
      have e1 := f.map_update_sub v a (v a) (w a)
      rw [Function.update_eq_self] at e1
      rw [← e1]
      apply hf _ a
      rw [Function.update_self]
      exact hJ a
    have h2 : f v' - f w ∈ P := by
      apply ih
      · intro i hi
        by_cases hia : i = a
        · subst hia; simp [v']
        · simp only [v', Function.update_of_ne hia]
          exact hv i (by simp [hia, hi])
      · intro i
        by_cases hia : i = a
        · subst hia; simp [v']
        · simp only [v', Function.update_of_ne hia]; exact hJ i
    have := P.add_mem h1 h2
    simpa using this

open OMA.S_mo_135115 in
theorem OMA.solution : type_of% @OMA.S_mo_135115.main := by
  intro D S K n src dst _ V _ _ b I hI
  classical
  let σ : ∀ d, V d ⧸ I d → V d := fun d => Function.surjInv (I d).mkQ_surjective
  have hσ : ∀ d (x : V d ⧸ I d), (I d).mkQ (σ d x) = x := fun d x =>
    Function.surjInv_eq (I d).mkQ_surjective x
  have hkey : ∀ s (v w : (i : Fin (n s)) → V (src s i)),
      (∀ i, (I _).mkQ (v i) = (I _).mkQ (w i)) → (I _).mkQ (b s v) = (I _).mkQ (b s w) := by
    intro s v w h
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    apply OMA.W2320.key135 (b s) (fun i => I (src s i)) (I (dst s)) (hI s)
    intro i
    have := h i
    rwa [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at this
  let q : Ops K (fun d => V d ⧸ I d) n src dst := fun s =>
    { toFun := fun v => (I _).mkQ (b s (fun i => σ _ (v i)))
      map_update_add' := by
        intro _ v i x y
        have e : ∀ z, (fun j => σ (src s j) (Function.update v i z j)) =
            Function.update (fun j => σ _ (v j)) i (σ _ z) := fun z => funext fun j =>
          Function.apply_update (fun j => σ (src s j)) v i z j
        rw [← map_add, e x, e y, ← MultilinearMap.map_update_add]
        apply hkey
        intro j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self, map_add, hσ]
        · simp [Function.update_of_ne hj]
      map_update_smul' := by
        intro _ v i c x
        have e : ∀ z, (fun j => σ (src s j) (Function.update v i z j)) =
            Function.update (fun j => σ _ (v j)) i (σ _ z) := fun z => funext fun j =>
          Function.apply_update (fun j => σ (src s j)) v i z j
        rw [← map_smul, e x, ← MultilinearMap.map_update_smul]
        apply hkey
        intro j
        by_cases hj : j = i
        · subst hj; simp [hσ]
        · simp [Function.update_of_ne hj] }
  have hq : ∀ s v, q s (fun i => (I _).mkQ (v i)) = (I _).mkQ (b s v) := by
    intro s v
    apply hkey
    intro i
    exact hσ _ _
  refine ⟨q, hq, ?_⟩
  have heval : ∀ (y : (d : D) → ℕ → V d ⧸ I d) d (a : Expr n src dst K d),
      eval q y a = (I d).mkQ (eval b (fun d i => σ d (y d i)) a) := by
    intro y d a
    induction a with
    | var d i => simp [eval, hσ]
    | zero d => simp [eval]
    | add a c iha ihc => simp [eval, iha, ihc]
    | scale k a iha => simp [eval, iha]
    | op s f ih =>
      simp only [eval]
      rw [← hq]
      congr 1
      funext i
      exact ih i
  intro d a c h y
  rw [heval, heval, h]
