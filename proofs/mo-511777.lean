import OMAStatements.S_mo_511777
import Mathlib

-- Problem: mo-511777
-- Upstream: https://mathoverflow.net/questions/511777
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_511777
open OMA.S_mo_511777
universe u
variable (k : Type u) [Field k]

abbrev B (i : ℤ) := i = 0 ∨ i = 1
def a (i : ℤ) : Fin 3 := if i = 0 then 1 else 0
abbrev N (v : Fin 3) := OMA.S_mo_511777.next v
lemma diff (v : Fin 3) : N v ≠ v := by fin_cases v <;> decide

abbrev D (i : ℤ) (v : Fin 3) := PLift (B i ∧ (v = a i ∨ v = N (a i)))
noncomputable section
open Classical
abbrev Y (i : ℤ) : Cycle k 3 where
  basis := D i
  finiteBasis _ := inferInstance
  arrow v :=
    if h : B i ∧ v = a i then
      { toFun := fun x _ => x ⟨h.1, Or.inl h.2⟩, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    else 0

abbrev P (i : ℤ) : Rep k 3 2 where
  toCycle := Y k i
  relation := by
    intro v
    apply LinearMap.ext
    intro x
    change (Y k i).arrow (N v) ((Y k i).arrow v x) = 0
    by_cases h : v = a i
    · subst v
      simp [Y, diff]
    · simp [Y,h]

variable {k} {i : ℤ} {M : Rep k 3 2}
def e (i : ℤ) (v : Fin 3) : (P k i).V v := fun _ => 1

lemma arr (h : B i) : (P k i).arrow (a i) (e i (a i)) = e i (N (a i)) := by
  simp [P,Y,h,e,N]
  rfl

lemma off (v : Fin 3) (h : v ≠ a i) : (P k i).arrow v = 0 := by
  simp [P,Y,h]

lemma uniq (f g : (P k i).Hom M)
    (he : B i → f.app (a i) (e i _) = g.app (a i) (e i _))
    (v : Fin 3) (x : (P k i).V v) : f.app v x = g.app v x := by
  by_cases hv : B i ∧ (v = a i ∨ v = N (a i))
  · have hx : x = x ⟨hv⟩ • e i v := by
      funext w
      exact (congrArg x (Subsingleton.elim w ⟨hv⟩)).trans (mul_one _).symm
    rw [hx, map_smul, map_smul]
    congr 1
    obtain ⟨h,rfl|rfl⟩ := hv
    · exact he h
    · rw [← arr h, f.comm, g.comm, he h]
  · have hx : x = 0 := funext fun w => (hv w.down).elim
    rw [hx, map_zero, map_zero]

def lift (h : B i) (y : M.V (a i)) : (P k i).Hom M where
  app v :=
    if t : v = a i then
      (LinearMap.proj (⟨h, Or.inl t⟩ : D i v)).smulRight (t.symm ▸ y : M.V v)
    else if r : v = N (a i) then
      (LinearMap.proj (⟨h, Or.inr r⟩ : D i v)).smulRight
        (r.symm ▸ M.arrow (a i) y : M.V v)
    else 0
  comm := by
    intro v x
    by_cases t : v = a i
    · subst v
      simp [show OMA.S_mo_511777.next (a i) ≠ a i from diff _, N, P, Y, h]
    rw [off v t, LinearMap.zero_apply, map_zero, dif_neg t]
    split
    · rename_i r
      subst v
      have hy := DFunLike.congr_fun (M.relation (a i)) y
      change M.arrow (N (a i)) (M.arrow (a i) y) = 0 at hy
      simp [hy]
    · simp

lemma gen (h : B i) (y : M.V (a i)) :
    (lift h y).app (a i) (e i _) = y := by
  simp [lift,e]

def z (A M : Rep k 3 2) : A.Hom M := ⟨fun _ => 0, by simp⟩

lemma proj (i : ℤ) : (P k i).Projective := by
  intro L R p hp f
  suffices ∃ g : (P k i).Hom L, B i →
      p.app (a i) (g.app (a i) (e i _)) = f.app (a i) (e i _) by
    obtain ⟨g,hg⟩ := this
    exact ⟨g, uniq ⟨fun v => (p.app v).comp (g.app v), by
      intro v x
      simp only [LinearMap.comp_apply, g.comm, p.comm]⟩ f hg⟩
  by_cases h : B i
  · obtain ⟨y,hy⟩ := hp (a i) (f.app (a i) (e i _))
    exact ⟨lift h y, fun _ => by rw [gen,hy]⟩
  exact ⟨z _ _, fun g => (h g).elim⟩

variable (k)
abbrev C : S_mo_511777.Complex k 3 2 where
  X := P k
  d i j _ := if h : i = 0 then lift (Or.inl h : B i) (e j (a i)) else z _ _
  sq := by
    intro i j l h g v x
    by_cases t : i = 0
    · simp [show j ≠ 0 by omega,z]
    · simp [t,z]

variable {k}
lemma neg {j : ℤ} (h : j < i) (f : (P k i).Hom (P k j)) (v) (x) :
    f.app v x = 0 := by
  apply uniq f (z _ _)
  intro hi
  funext w
  obtain ⟨hj,hw⟩ := w.down
  change i = 0 ∨ i = 1 at hi
  change j = 0 ∨ j = 1 at hj
  have ti : i = 1 := by omega
  have tj : j = 0 := by omega
  subst i j
  exact (show ¬(a 1 = a 0 ∨ a 1 = N (a 0)) by unfold a; norm_num; decide) hw |>.elim

lemma scalar (f : (P k i).Hom (P k i)) :
    ∃ c : k, ∀ v x, f.app v x = c • x := by
  suffices ∃ c : k, B i → f.app (a i) (e i _) = c • e i _ by
    obtain ⟨c,h⟩ := this
    exact ⟨c, uniq f ⟨fun _ => c • LinearMap.id, by simp⟩ h⟩
  by_cases h : B i
  · refine ⟨f.app (a i) (e i _) ⟨h,Or.inl rfl⟩, fun _ => ?_⟩
    funext w
    exact (congrArg (f.app (a i) (e i _)) (Subsingleton.elim w _)).trans (mul_one _).symm
  exact ⟨0,fun g => (h g).elim⟩

lemma dgen : ((C k).d 0 1 rfl).app (a 0) (e 0 _) = e 1 (a 0) := by
  change (if h : (0 : ℤ) = 0 then lift (Or.inl h : B 0) (e 1 (a 0) : (P k 1).V _) else z _ _).app _ _ = _
  rw [dif_pos rfl]
  exact gen (i := 0) (M := P k 1) _ _

lemma cancel {c d : k} (h : c • e (k := k) 1 (a 0) = d • e 1 (a 0)) : c = d := by
  have hw := congrFun h (⟨Or.inr rfl, Or.inr (by decide +kernel)⟩ : D 1 (a 0))
  change c * 1 = d * 1 at hw
  simpa using hw

lemma brick : (C k).Brick := by
  constructor
  · intro f
    obtain ⟨c,hc⟩ := scalar (i := 0) (k := k) (f.app 0 0 rfl)
    obtain ⟨d,hd⟩ := scalar (i := 1) (k := k) (f.app 1 1 rfl)
    have eq := f.comm 0 1 0 1 rfl rfl rfl rfl (a 0) (e 0 _)
    rw [dgen, hd, hc, map_smul, dgen] at eq
    have ed : d = c := cancel (by simpa [shiftSign] using eq)
    subst d
    refine ⟨c, ⟨fun _ _ _ => z _ _, ?_⟩, ?_⟩
    · intro i j h v x
      have : j = i := by omega
      cases this
      simp [GradedMap.scalar,z]
      refine uniq (M := P k i) (i := i) (f.app i i (by omega)) ⟨fun _ => c • LinearMap.id, by simp⟩ ?_ v x
      rintro (rfl|rfl)
      · exact hc _ _
      · exact hd _ _
    · rintro b ⟨H,hH⟩
      have ht := hH 1 1 rfl (a 0) (e 1 _)
      rw [hd, neg (k := k) (i := 1) (j := 1 - 1) (by omega) (H 1 (1 - 1) (by omega)),
        neg (k := k) (i := 1 + 1) (j := 1) (by omega) (H (1 + 1) 1 (by omega))] at ht
      exact cancel (by simpa [GradedMap.scalar] using ht.symm)
  · intro n hn f
    refine ⟨fun _ _ _ => z _ _, ?_⟩
    intro i j h v x
    simp [z,GradedMap.zero]
    exact neg (k := k) (i := i) (j := j) (by omega) _ _ _

lemma emptyV {v : Fin 3} (h : ¬(B i ∧ (v = a i ∨ v = N (a i))))
    (x : (P k i).V v) : x = 0 := funext fun w => (h w.down).elim

lemma bounded : (C k).Bounded := by
  have he (i : ℤ) (hi : i < 0 ∨ 1 < i) (v) (x : (P k i).V v) : x = 0 :=
    emptyV (by unfold B; omega) x
  refine ⟨⟨1, fun i h v => ⟨fun x y => (he i (.inr h) v x).trans (he i (.inr h) v y).symm⟩⟩,
    0,1,?_⟩
  intro i hi v x _
  exact ⟨0, (map_zero _).trans (he i hi v x).symm⟩

lemma failAt (i : ℤ) (v : Fin 3) (w : D i v)
    (l : ¬(B (i-1) ∧ (v = a (i-1) ∨ v = N (a (i-1)))))
    (r : ¬(B (i+1) ∧ (v = a (i+1) ∨ v = N (a (i+1))))) :
    ¬ (C k).ExactAt i := by
  intro h
  obtain ⟨y,hy⟩ := h v (e i v) (emptyV r _)
  rw [emptyV l y, map_zero] at hy
  exact zero_ne_one (α := k) (congrFun hy w)

end
end OMA.Aux_mo_511777

open OMA.Aux_mo_511777 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511777.main) := by
  intro h
  let K := AlgebraicClosure (ULift ℚ)
  obtain ⟨q,hq⟩ := h K 3 2 (by decide) (by decide) (C K) (proj (k := K)) bounded brick
  have h0 := failAt (k := K) 0 2 ⟨by unfold B a; decide⟩
    (by unfold B a; decide) (by unfold B a; decide)
  have h1 := failAt (k := K) 1 0 ⟨by unfold B a; decide⟩
    (by unfold B a; decide) (by unfold B a; decide)
  by_cases t : 0 = q
  · exact h1 (hq 1 (by omega))
  exact h0 (hq 0 t)
