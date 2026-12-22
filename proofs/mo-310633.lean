import OMAStatements.S_mo_310633
import Mathlib
-- Credit: @pankajarm

namespace X211W4G

open OMA.S_mo_310633

/-- chain as finitely supported function -/
noncomputable def toF {α : Type} (l : Chain α) : α →₀ ℤ :=
  (l.map (fun p => Finsupp.single p.2 p.1)).sum

theorem toF_nil {α : Type} : toF ([] : Chain α) = 0 := rfl

theorem toF_cons {α : Type} (k : ℤ) (a : α) (l : Chain α) :
    toF ((k, a) :: l) = Finsupp.single a k + toF l := by
  simp [toF]

theorem toF_append {α : Type} (l1 l2 : Chain α) : toF (l1 ++ l2) = toF l1 + toF l2 := by
  simp [toF]

theorem toF_scale {α : Type} (k : ℤ) (l : Chain α) :
    toF (l.map (fun p => (k * p.1, p.2))) = k • toF l := by
  induction l with
  | nil => simp [toF]
  | cons p l ih =>
    rw [List.map_cons, toF_cons, ih, toF_cons, smul_add, Finsupp.smul_single, smul_eq_mul]

theorem eval_toF {α : Type} [DecidableEq α] (l : Chain α) (x : α) : evalCoeff l x = toF l x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, a⟩ := p
    rw [evalCoeff, toF_cons, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases h : x = a
    · subst h; simp
    · simp [h, Ne.symm h]

theorem equiv_iff {α : Type} [DecidableEq α] (c1 c2 : Chain α) :
    ChainEquiv c1 c2 ↔ toF c1 = toF c2 := by
  unfold ChainEquiv
  simp only [eval_toF]
  exact ⟨fun h => Finsupp.ext h, fun h x => by rw [h]⟩

/-- linear extension -/
noncomputable def Lin {α β : Type} (F : α → Chain β) : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun a => toF (F a))

theorem Lin_single {α β : Type} (F : α → Chain β) (a : α) (k : ℤ) :
    Lin F (Finsupp.single a k) = k • toF (F a) := by
  simp [Lin]

theorem toF_lift {α β : Type} (F : α → Chain β) (c : Chain α) :
    toF (liftChain F c) = Lin F (toF c) := by
  induction c with
  | nil => simp [liftChain, toF_nil]
  | cons p c ih =>
    obtain ⟨k, a⟩ := p
    rw [liftChain, toF_append, toF_scale, ih, toF_cons, map_add, Lin_single]

theorem toF_one {α : Type} (a : α) : toF [((1 : ℤ), a)] = Finsupp.single a 1 := by
  simp [toF]

theorem toF_finRange {β : Type} {m : ℕ} (c : Fin m → ℤ) (b : Fin m → β) :
    toF ((List.finRange m).map (fun k => (c k, b k))) = ∑ k, Finsupp.single (b k) (c k) := by
  rw [toF, List.map_map, Fin.sum_univ_def]
  rfl

theorem ext1 {α β : Type} (φ ψ : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ))
    (h : ∀ a, φ (Finsupp.single a 1) = ψ (Finsupp.single a 1)) : φ = ψ :=
  Finsupp.lhom_ext' fun a => LinearMap.ext_ring (h a)

theorem Lin_one {α β : Type} (F : α → Chain β) (a : α) :
    Lin F (Finsupp.single a 1) = toF (F a) := by
  rw [Lin_single, one_smul]

/-- InjectiveMod from injectivity of the linear map -/
theorem injMod_of {α β : Type} [DecidableEq α] [DecidableEq β] (F : α → Chain β)
    (h : Function.Injective (Lin F)) : InjectiveMod (liftChain F) := by
  intro x1 x2 hx
  rw [equiv_iff, toF_lift, toF_lift] at hx
  rw [equiv_iff]
  exact h hx

theorem signInt_succ (k : ℕ) : signInt (k + 1) = - signInt k := by
  unfold signInt
  split_ifs <;> omega


theorem cons_zero {G : Type} {n : ℕ} (g : G) (f : Fin n → G) : consTuple g f 0 = g := by
  simp [consTuple]

theorem cons_succ {G : Type} {n : ℕ} (g : G) (f : Fin n → G) (i : Fin n) :
    consTuple g f i.succ = f i := by
  simp [consTuple]

theorem cons_head_tail {G : Type} {n : ℕ} (f : Fin (n + 1) → G) :
    consTuple (f 0) (fun i => f i.succ) = f := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [cons_zero]
  · rw [cons_succ]

theorem face_zero_cons {G : Type} [Group G] {n : ℕ} (g : G) (f : Fin n → G) :
    barFace (0 : Fin (n + 2)) ((1 : G), consTuple g f) = (g, f) := by
  simp only [barFace, Fin.val_zero, dite_true, one_mul, cons_zero, cons_succ]

theorem face_succ_cons {G : Type} [Group G] {n : ℕ} (j : Fin (n + 2)) (g : G)
    (f : Fin (n + 1) → G) :
    barFace j.succ ((1 : G), consTuple g f) =
      ((1 : G), consTuple (barFace j (g, f)).1 (barFace j (g, f)).2) := by
  rcases j with ⟨j, hj⟩
  simp only [barFace, Fin.succ_mk]
  split_ifs <;> (try (first | contradiction | omega)) <;> refine Prod.ext ?_ ?_ <;> (try simp; done) <;> funext i <;>
    simp only [mergeTuple, consTuple] <;> split_ifs <;>
    first | omega | (congr 1; ext; simp; omega) | (congr 1 <;> (congr 1; ext; simp; omega)) | (simp_all; done)

noncomputable def Dm {G : Type} [Group G] (n : ℕ) :
    (BarElem G (n + 1) →₀ ℤ) →ₗ[ℤ] (BarElem G n →₀ ℤ) := Lin barDiffRaw

noncomputable def Sm {G : Type} [Group G] (n : ℕ) :
    (BarElem G n →₀ ℤ) →ₗ[ℤ] (BarElem G (n + 1) →₀ ℤ) :=
  Lin (fun e : BarElem G n => [((1 : ℤ), ((1 : G), consTuple e.1 e.2))])

noncomputable def Am {G : Type} : (BarElem G 0 →₀ ℤ) →ₗ[ℤ] (Unit →₀ ℤ) :=
  Lin (fun _ => [((1 : ℤ), ())])

noncomputable def Em {G : Type} [Group G] : (Unit →₀ ℤ) →ₗ[ℤ] (BarElem G 0 →₀ ℤ) :=
  Lin (fun _ => [((1 : ℤ), ((1 : G), fun i => Fin.elim0 i))])

noncomputable def Actm {G : Type} [Group G] (n : ℕ) (h : G) :
    (BarElem G n →₀ ℤ) →ₗ[ℤ] (BarElem G n →₀ ℤ) :=
  Lin (fun e : BarElem G n => [((1 : ℤ), (h * e.1, e.2))])

theorem Dm_single {G : Type} [Group G] {n : ℕ} (e : BarElem G (n + 1)) :
    Dm n (Finsupp.single e 1) = ∑ k : Fin (n + 2), Finsupp.single (barFace k e) (signInt k.val) := by
  rw [Dm, Lin_one]
  exact toF_finRange (fun k => signInt k.val) (fun k => barFace k e)

theorem Sm_single {G : Type} [Group G] {n : ℕ} (e : BarElem G n) :
    Sm n (Finsupp.single e 1) = Finsupp.single ((1 : G), consTuple e.1 e.2) 1 := by
  rw [Sm, Lin_one, toF_one]

theorem Actm_single {G : Type} [Group G] {n : ℕ} (h : G) (e : BarElem G n) :
    Actm n h (Finsupp.single e 1) = Finsupp.single (h * e.1, e.2) 1 := by
  rw [Actm, Lin_one, toF_one]

theorem Am_single {G : Type} (e : BarElem G 0) :
    Am (Finsupp.single e 1) = Finsupp.single () 1 := by
  rw [Am, Lin_one, toF_one]

theorem Em_single {G : Type} [Group G] :
    (Em : (Unit →₀ ℤ) →ₗ[ℤ] (BarElem G 0 →₀ ℤ)) (Finsupp.single () 1) =
      Finsupp.single ((1 : G), fun i => Fin.elim0 i) 1 := by
  rw [Em, Lin_one, toF_one]

theorem signInt_zero : signInt 0 = 1 := rfl

theorem homot_basis {G : Type} [Group G] (n : ℕ) (e : BarElem G (n + 1)) :
    Dm (n + 1) (Sm (n + 1) (Finsupp.single e 1)) + Sm n (Dm n (Finsupp.single e 1)) =
      Finsupp.single e 1 := by
  rw [Sm_single, Dm_single, Fin.sum_univ_succ, Dm_single, map_sum]
  simp only [Fin.val_zero, Fin.val_succ, signInt_succ, signInt_zero]
  rw [face_zero_cons]
  simp only [face_succ_cons]
  have : ∀ k : Fin (n + 2), Sm n (Finsupp.single (barFace k e) (signInt k.val)) =
      Finsupp.single ((1 : G), consTuple (barFace k e).1 (barFace k e).2) (signInt k.val) := by
    intro k
    rw [← mul_one (signInt k.val), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Sm_single,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [this, Finsupp.single_neg]
  rw [add_assoc, ← Finset.sum_add_distrib]
  simp

theorem homot0_basis {G : Type} [Group G] (e : BarElem G 0) :
    Dm 0 (Sm 0 (Finsupp.single e 1)) + Em (Am (Finsupp.single e 1)) = Finsupp.single e 1 := by
  rw [Sm_single, Dm_single, Am_single, Em_single, Fin.sum_univ_two]
  have h1 : barFace (0 : Fin 2) ((1 : G), consTuple e.1 e.2) = e := face_zero_cons _ _
  have h2 : barFace (1 : Fin 2) ((1 : G), consTuple e.1 e.2) = ((1 : G), fun i => Fin.elim0 i) := by
    simp only [barFace]
    refine Prod.ext rfl ?_
    funext i
    exact Fin.elim0 i
  rw [h1, h2]
  simp [signInt]

theorem aug_basis {G : Type} [Group G] (e : BarElem G 1) :
    Am (Dm 0 (Finsupp.single e 1)) = 0 := by
  rw [Dm_single, map_sum, Fin.sum_univ_two]
  have : ∀ (x : BarElem G 0) (k : ℤ), Am (Finsupp.single x k) = Finsupp.single () k := by
    intro x k
    rw [← mul_one k, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Am_single,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [this, this]
  simp [signInt]

theorem face_act {G : Type} [Group G] {n : ℕ} (h : G) (k : Fin (n + 2)) (e : BarElem G (n + 1)) :
    barFace k (h * e.1, e.2) = (h * (barFace k e).1, (barFace k e).2) := by
  simp only [barFace]
  split_ifs <;> simp [mul_assoc]

theorem equivar_basis {G : Type} [Group G] (n : ℕ) (h : G) (e : BarElem G (n + 1)) :
    Dm n (Actm (n + 1) h (Finsupp.single e 1)) = Actm n h (Dm n (Finsupp.single e 1)) := by
  rw [Actm_single, Dm_single, Dm_single, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [face_act]
  simp only [Actm, Lin_single, toF_one, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem homot {G : Type} [Group G] (n : ℕ) (y : BarElem G (n + 1) →₀ ℤ) :
    Dm (n + 1) (Sm (n + 1) y) + Sm n (Dm n y) = y := by
  have : (Dm (G := G) (n + 1)).comp (Sm (n + 1)) + (Sm n).comp (Dm n) = LinearMap.id :=
    ext1 _ _ (fun e => by simpa using homot_basis n e)
  simpa using LinearMap.congr_fun this y

theorem homot0 {G : Type} [Group G] (y : BarElem G 0 →₀ ℤ) :
    Dm 0 (Sm 0 y) + Em (Am y) = y := by
  have : (Dm (G := G) 0).comp (Sm 0) + ((Em (G := G)).comp (Am (G := G))) = (LinearMap.id : (BarElem G 0 →₀ ℤ) →ₗ[ℤ] _) :=
    ext1 _ _ (fun e => by simpa using homot0_basis e)
  simpa using LinearMap.congr_fun this y

theorem aug_D {G : Type} [Group G] (y : BarElem G 1 →₀ ℤ) : Am (Dm 0 y) = 0 := by
  have : (Am (G := G)).comp (Dm 0) = (0 : (BarElem G 1 →₀ ℤ) →ₗ[ℤ] _) :=
    ext1 _ _ (fun e => by simpa using aug_basis e)
  simpa using LinearMap.congr_fun this y

theorem equivar {G : Type} [Group G] (n : ℕ) (h : G) (y : BarElem G (n + 1) →₀ ℤ) :
    Dm n (Actm (n + 1) h y) = Actm n h (Dm n y) := by
  have : (Dm (G := G) n).comp (Actm (n + 1) h) = (Actm n h).comp (Dm n) :=
    ext1 _ _ (fun e => by simpa using equivar_basis n h e)
  simpa using LinearMap.congr_fun this y

theorem dd_of {G : Type} [Group G] (n : ℕ)
    (h : ∀ y : BarElem G (n + 1) →₀ ℤ, Dm n (Dm (n + 1) (Sm (n + 1) y)) = 0) :
    ∀ w : BarElem G (n + 2) →₀ ℤ, Dm n (Dm (n + 1) w) = 0 := by
  have : (Dm (G := G) n).comp (Dm (n + 1)) = (0 : (BarElem G (n + 2) →₀ ℤ) →ₗ[ℤ] _) := by
    refine ext1 _ _ (fun e => ?_)
    have he : Finsupp.single e (1 : ℤ) =
        Actm (n + 2) e.1 (Sm (n + 1) (Finsupp.single (e.2 0, fun i => e.2 i.succ) 1)) := by
      rw [Sm_single, Actm_single, mul_one]
      simp only [cons_head_tail]
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [he, equivar, equivar, h, map_zero]
  intro w
  simpa using LinearMap.congr_fun this w

theorem dd {G : Type} [Group G] (n : ℕ) (w : BarElem G (n + 2) →₀ ℤ) :
    Dm n (Dm (n + 1) w) = 0 := by
  induction n with
  | zero =>
    refine dd_of 0 (fun y => ?_) w
    have h1 := homot 0 y
    rw [eq_sub_of_add_eq h1, map_sub]
    have h2 := homot0 (Dm 0 y)
    rw [aug_D, map_zero, add_zero] at h2
    rw [h2, sub_self]
  | succ m ih =>
    refine dd_of (m + 1) (fun y => ?_) w
    have h1 := homot (m + 1) y
    rw [eq_sub_of_add_eq h1, map_sub]
    have h2 := homot m (Dm (m + 1) y)
    rw [ih, map_zero, add_zero] at h2
    rw [h2, sub_self]

theorem part1a {G : Type} [Group G] (x : Chain (BarElem G 1)) :
    ChainEquiv (barAug (barDiff 0 x)) [] := by
  rw [equiv_iff]
  unfold barAug barDiff
  rw [toF_lift, toF_lift, toF_nil]
  exact aug_D _

theorem part1b {G : Type} [Group G] [DecidableEq G] (n : ℕ) (x : Chain (BarElem G (n + 2))) :
    ChainEquiv (barDiff n (barDiff (n + 1) x)) [] := by
  rw [equiv_iff]
  unfold barDiff
  rw [toF_lift, toF_lift, toF_nil]
  exact dd n _

theorem part1c {G : Type} [Group G] [DecidableEq G] (x : Chain (BarElem G 0)) :
    ChainEquiv (barDiff 0 (barHomotopy 0 x) ++ barAugSec (barAug x)) x := by
  rw [equiv_iff]
  unfold barAug barDiff barHomotopy barAugSec
  rw [toF_append, toF_lift, toF_lift, toF_lift, toF_lift]
  exact homot0 _

theorem part1d {G : Type} [Group G] [DecidableEq G] (n : ℕ) (x : Chain (BarElem G (n + 1))) :
    ChainEquiv (barDiff (n + 1) (barHomotopy (n + 1) x) ++ barHomotopy n (barDiff n x)) x := by
  rw [equiv_iff]
  unfold barDiff barHomotopy
  rw [toF_append, toF_lift, toF_lift, toF_lift, toF_lift]
  exact homot n _

theorem npr_pos {G : Type} [Group G] [DecidableEq G] {n : ℕ} (g : G) (f : Fin n → G)
    (h : ∀ i, f i ≠ 1) : normProjRaw (g, f) = [((1 : ℤ), (g, ⟨f, h⟩))] := by
  unfold normProjRaw
  split
  · rfl
  · contradiction

theorem npr_neg {G : Type} [Group G] [DecidableEq G] {n : ℕ} (g : G) (f : Fin n → G)
    (h : ¬ ∀ i, f i ≠ 1) : normProjRaw (g, f) = [] := by
  unfold normProjRaw
  split
  · contradiction
  · rfl

theorem cpr_pos {G : Type} [Group G] [DecidableEq G] {n : ℕ} (f : Fin n → G)
    (h : ∀ i, f i ≠ 1) : cellBGProjRaw f = [((1 : ℤ), ⟨f, h⟩)] := by
  unfold cellBGProjRaw
  split
  · rfl
  · contradiction

theorem cpr_neg {G : Type} [Group G] [DecidableEq G] {n : ℕ} (f : Fin n → G)
    (h : ¬ ∀ i, f i ≠ 1) : cellBGProjRaw f = [] := by
  unfold cellBGProjRaw
  split
  · contradiction
  · rfl

theorem face_deg {G : Type} [Group G] {n : ℕ} (g : G) (f : Fin (n + 1) → G) (k : Fin (n + 2))
    (i : Fin (n + 1)) (hi : f i = 1) (hk1 : k ≠ i.castSucc) (hk2 : k ≠ i.succ) :
    ¬ ∀ p, (barFace k (g, f)).2 p ≠ 1 := by
  rcases i with ⟨i, hi'⟩
  have hk1' : k.val ≠ i := fun h => hk1 (Fin.ext (by simp [h]))
  have hk2' : k.val ≠ i + 1 := fun h => hk2 (Fin.ext (by simp [h]))
  have hk := k.2
  clear hk1 hk2
  have hone : ∀ a (ha : a < n + 1), a = i → f ⟨a, ha⟩ = 1 := by
    intro a ha hai
    subst hai
    exact hi
  have hones : ∀ p : Fin n, p.val + 1 = i → f p.succ = 1 := fun p hp => hone _ _ hp
  intro hall
  by_cases hlt : k.val < i
  · apply hall ⟨i - 1, by omega⟩
    unfold barFace
    split_ifs <;> skip
    · exact hones _ (by simp; omega)
    · omega
    · simp only [mergeTuple]
      split_ifs <;> skip
      · omega
      · omega
      · exact hone _ _ (by first | omega | (simp; omega))
  · apply hall ⟨i, by omega⟩
    unfold barFace
    split_ifs <;> skip
    · omega
    · exact hone _ _ (by simp)
    · simp only [mergeTuple]
      split_ifs <;> skip
      · exact hone _ _ (by simp)
      · omega
      · omega

theorem face_eq {G : Type} [Group G] {n : ℕ} (g : G) (f : Fin (n + 1) → G)
    (i : Fin (n + 1)) (hi : f i = 1) :
    barFace i.castSucc (g, f) = barFace i.succ (g, f) := by
  rcases i with ⟨i, hi'⟩
  have hone : ∀ a (ha : a < n + 1), a = i → f ⟨a, ha⟩ = 1 := by
    intro a ha hai
    subst hai
    exact hi
  have hone0 : i = 0 → f 0 = 1 := fun h => hone 0 _ h.symm
  have hones : ∀ p : Fin n, p.val + 1 = i → f p.succ = 1 := fun p hp => hone _ _ hp
  simp only [barFace, Fin.castSucc_mk, Fin.succ_mk]
  split_ifs <;> (try (first | contradiction | omega)) <;> refine Prod.ext ?_ ?_ <;>
    (try (simp (disch := omega) only [hone0, mul_one]; done)) <;> funext p <;>
    simp only [mergeTuple] <;> (try split_ifs) <;>
    (try simp (disch := first | omega | (simp only [Fin.val_succ]; omega)) only [hone, hones, hone0, mul_one, one_mul]) <;>
    first | omega | rfl | (congr 1; ext; simp; omega) | (exfalso; have := p.2; omega) | skip

noncomputable def Nm {G : Type} [Group G] [DecidableEq G] (n : ℕ) :
    (BarElem G n →₀ ℤ) →ₗ[ℤ] (NBarElem G n →₀ ℤ) := Lin (normProjRaw (n := n))

noncomputable def Im {G : Type} [Group G] (n : ℕ) :
    (NBarElem G n →₀ ℤ) →ₗ[ℤ] (BarElem G n →₀ ℤ) :=
  Lin (fun e : NBarElem G n => [((1 : ℤ), (e.1, e.2.1))])

theorem smul_one_single {α : Type} (a : α) (k : ℤ) :
    Finsupp.single a k = k • Finsupp.single a (1 : ℤ) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem Nm_pos {G : Type} [Group G] [DecidableEq G] {n : ℕ} (g : G) (f : Fin n → G)
    (h : ∀ i, f i ≠ 1) : Nm n (Finsupp.single (g, f) 1) = Finsupp.single (g, ⟨f, h⟩) 1 := by
  rw [Nm, Lin_one, npr_pos g f h, toF_one]

theorem Nm_neg {G : Type} [Group G] [DecidableEq G] {n : ℕ} (g : G) (f : Fin n → G)
    (h : ¬ ∀ i, f i ≠ 1) : Nm n (Finsupp.single (g, f) 1) = 0 := by
  rw [Nm, Lin_one, npr_neg g f h, toF_nil]

theorem Im_single {G : Type} [Group G] {n : ℕ} (e : NBarElem G n) :
    Im n (Finsupp.single e 1) = Finsupp.single (e.1, e.2.1) 1 := by
  rw [Im, Lin_one, toF_one]

theorem deg_kill {G : Type} [Group G] [DecidableEq G] {n : ℕ} (g : G) (f : Fin (n + 1) → G)
    (hdeg : ¬ ∀ i, f i ≠ 1) : Nm n (Dm n (Finsupp.single (g, f) 1)) = 0 := by
  push_neg at hdeg
  obtain ⟨i, hi⟩ := hdeg
  rw [Dm_single, map_sum]
  have hne : (i.castSucc : Fin (n + 2)) ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  rw [Fintype.sum_eq_add i.castSucc i.succ hne]
  · rw [face_eq g f i hi, Fin.val_succ, Fin.coe_castSucc, signInt_succ, smul_one_single,
      smul_one_single _ (-signInt i.val), map_smul, map_smul, neg_smul, add_neg_cancel]
  · intro k ⟨hk1, hk2⟩
    have hd := face_deg g f k i hi hk1 hk2
    rw [smul_one_single, map_smul]
    have : barFace k (g, f) = ((barFace k (g, f)).1, (barFace k (g, f)).2) := rfl
    rw [this, Nm_neg _ _ hd, smul_zero]

theorem NI {G : Type} [Group G] [DecidableEq G] (n : ℕ) (y : NBarElem G n →₀ ℤ) :
    Nm n (Im n y) = y := by
  have : (Nm (G := G) n).comp (Im n) = LinearMap.id := by
    refine ext1 _ _ (fun e => ?_)
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [Im_single, Nm_pos _ _ e.2.2]
  simpa using LinearMap.congr_fun this y

theorem IN0 {G : Type} [Group G] [DecidableEq G] (y : BarElem G 0 →₀ ℤ) :
    Im 0 (Nm 0 y) = y := by
  have : (Im (G := G) 0).comp (Nm 0) = LinearMap.id := by
    refine ext1 _ _ (fun e => ?_)
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have h : ∀ i : Fin 0, e.2 i ≠ 1 := fun i => Fin.elim0 i
    rw [show e = (e.1, e.2) from rfl, Nm_pos _ _ h, Im_single]
  simpa using LinearMap.congr_fun this y

theorem chainN {G : Type} [Group G] [DecidableEq G] (n : ℕ) (y : BarElem G (n + 1) →₀ ℤ) :
    Nm n (Dm n y) = Nm n (Dm n (Im (n + 1) (Nm (n + 1) y))) := by
  have : (Nm (G := G) n).comp (Dm n) = ((Nm n).comp (Dm n)).comp ((Im (n + 1)).comp (Nm (n + 1))) := by
    refine ext1 _ _ (fun e => ?_)
    simp only [LinearMap.comp_apply]
    by_cases h : ∀ i, e.2 i ≠ 1
    · rw [show e = (e.1, e.2) from rfl, Nm_pos _ _ h, Im_single]
    · rw [show e = (e.1, e.2) from rfl, Nm_neg _ _ h, map_zero, map_zero, map_zero, deg_kill _ _ h]
  simpa using LinearMap.congr_fun this y

theorem NS_IN {G : Type} [Group G] [DecidableEq G] (n : ℕ) (y : BarElem G n →₀ ℤ) :
    Nm (n + 1) (Sm n y) = Nm (n + 1) (Sm n (Im n (Nm n y))) := by
  have : (Nm (G := G) (n + 1)).comp (Sm n) = ((Nm (n + 1)).comp (Sm n)).comp ((Im n).comp (Nm n)) := by
    refine ext1 _ _ (fun e => ?_)
    simp only [LinearMap.comp_apply]
    by_cases h : ∀ i, e.2 i ≠ 1
    · rw [show e = (e.1, e.2) from rfl, Nm_pos _ _ h, Im_single]
    · rw [show e = (e.1, e.2) from rfl, Nm_neg _ _ h, map_zero, map_zero, map_zero, Sm_single]
      apply Nm_neg
      push_neg at h ⊢
      obtain ⟨i, hi⟩ := h
      exact ⟨i.succ, by rw [cons_succ]; exact hi⟩
  simpa using LinearMap.congr_fun this y

theorem toF_nbarDiff {G : Type} [Group G] [DecidableEq G] (n : ℕ) (x : Chain (NBarElem G (n + 1))) :
    toF (nbarDiff n x) = Nm n (Dm n (Im (n + 1) (toF x))) := by
  unfold nbarDiff
  rw [toF_lift]
  generalize toF x = y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add, map_add]
  | single e k =>
    rw [smul_one_single, map_smul, map_smul, map_smul, map_smul, Lin_one, toF_lift, Im_single,
      Dm, Lin_one]
    rfl

theorem toF_normProj {G : Type} [Group G] [DecidableEq G] (n : ℕ) (x : Chain (BarElem G n)) :
    toF (normProj n x) = Nm n (toF x) := by
  unfold normProj
  rw [toF_lift]
  rfl

theorem toF_barDiff {G : Type} [Group G] (n : ℕ) (x : Chain (BarElem G (n + 1))) :
    toF (barDiff n x) = Dm n (toF x) := by
  unfold barDiff
  rw [toF_lift]
  rfl

theorem toF_nbarHomotopy {G : Type} [Group G] [DecidableEq G] (n : ℕ) (x : Chain (NBarElem G n)) :
    toF (nbarHomotopy n x) = Nm (n + 1) (Sm n (Im n (toF x))) := by
  unfold nbarHomotopy
  rw [toF_lift]
  generalize toF x = y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add, map_add]
  | single e k =>
    rw [smul_one_single, map_smul, map_smul, map_smul, map_smul, Lin_one, Im_single, Sm_single,
      Nm, Lin_one]

theorem toF_nbarAug {G : Type} [Group G] (x : Chain (NBarElem G 0)) :
    toF (nbarAug x) = Am (Im 0 (toF x)) := by
  unfold nbarAug
  rw [toF_lift]
  generalize toF x = y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]
  | single e k =>
    rw [smul_one_single, map_smul, map_smul, map_smul, Lin_one, Im_single, Am_single, toF_one]

theorem toF_nbarAugSec {G : Type} [Group G] [DecidableEq G] (x : Chain Unit) :
    toF (nbarAugSec (G := G) x) = Nm 0 (Em (toF x)) := by
  unfold nbarAugSec
  rw [toF_lift]
  generalize toF x = y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]
  | single e k =>
    rw [smul_one_single, map_smul, map_smul, map_smul, Lin_one, Em_single, toF_one]
    rw [Nm_pos _ _ (fun i => Fin.elim0 i)]

theorem part1e {G : Type} [Group G] [DecidableEq G] (n : ℕ) (x : Chain (BarElem G (n + 1))) :
    ChainEquiv (nbarDiff n (normProj (n + 1) x)) (normProj n (barDiff n x)) := by
  rw [equiv_iff, toF_nbarDiff, toF_normProj, toF_normProj, toF_barDiff, ← chainN]

theorem part1f {G : Type} [Group G] [DecidableEq G] (x : Chain (NBarElem G 1)) :
    ChainEquiv (nbarAug (nbarDiff 0 x)) [] := by
  rw [equiv_iff, toF_nbarAug, toF_nbarDiff, IN0, aug_D, toF_nil]

theorem part1g {G : Type} [Group G] [DecidableEq G] (n : ℕ) (x : Chain (NBarElem G (n + 2))) :
    ChainEquiv (nbarDiff n (nbarDiff (n + 1) x)) [] := by
  rw [equiv_iff, toF_nbarDiff, toF_nbarDiff, ← chainN, dd, map_zero, toF_nil]

theorem part1h {G : Type} [Group G] [DecidableEq G] (x : Chain (NBarElem G 0)) :
    ChainEquiv (nbarDiff 0 (nbarHomotopy 0 x) ++ nbarAugSec (nbarAug x)) x := by
  rw [equiv_iff, toF_append, toF_nbarDiff, toF_nbarHomotopy, toF_nbarAugSec, toF_nbarAug,
    ← chainN, ← map_add, homot0, NI]

theorem part1i {G : Type} [Group G] [DecidableEq G] (n : ℕ) (x : Chain (NBarElem G (n + 1))) :
    ChainEquiv (nbarDiff (n + 1) (nbarHomotopy (n + 1) x) ++ nbarHomotopy n (nbarDiff n x)) x := by
  rw [equiv_iff, toF_append, toF_nbarDiff, toF_nbarHomotopy, toF_nbarHomotopy, toF_nbarDiff,
    ← chainN, ← NS_IN, ← map_add, homot, NI]

noncomputable def Cbm {G : Type} [Group G] (n : ℕ) :
    (NBarElem G n →₀ ℤ) →ₗ[ℤ] (CellBG G n →₀ ℤ) := Lin (fun e : NBarElem G n => [((1 : ℤ), e.2)])

noncomputable def CellDm {G : Type} [Group G] [DecidableEq G] (n : ℕ) :
    (CellBG G (n + 1) →₀ ℤ) →ₗ[ℤ] (CellBG G n →₀ ℤ) :=
  Lin (fun c : CellBG G (n + 1) => liftChain cellBGProjRaw
    ((List.finRange (n + 2)).map (fun k => (signInt k.val, nerveFace k c.1))))

noncomputable def rawCell {G : Type} [Group G] [DecidableEq G] {n : ℕ} (f : Fin (n + 1) → G) :
    CellBG G n →₀ ℤ :=
  ∑ k : Fin (n + 2), signInt k.val • toF (cellBGProjRaw (nerveFace k f))

theorem Cbm_single {G : Type} [Group G] {n : ℕ} (e : NBarElem G n) :
    Cbm n (Finsupp.single e 1) = Finsupp.single e.2 1 := by
  rw [Cbm, Lin_one, toF_one]

theorem CbN {G : Type} [Group G] [DecidableEq G] {n : ℕ} (g : G) (f : Fin n → G) :
    Cbm n (Nm n (Finsupp.single (g, f) 1)) = toF (cellBGProjRaw f) := by
  by_cases h : ∀ i, f i ≠ 1
  · rw [Nm_pos _ _ h, Cbm_single, cpr_pos _ h, toF_one]
  · rw [Nm_neg _ _ h, map_zero, cpr_neg _ h, toF_nil]

theorem face_nerve {G : Type} [Group G] {n : ℕ} (k : Fin (n + 2)) (g : G) (f : Fin (n + 1) → G) :
    (barFace k (g, f)).2 = nerveFace k f := by
  unfold barFace nerveFace
  split_ifs <;> rfl

theorem CellDm_single {G : Type} [Group G] [DecidableEq G] {n : ℕ} (c : CellBG G (n + 1)) :
    CellDm n (Finsupp.single c 1) = rawCell c.1 := by
  rw [CellDm, Lin_one, toF_lift, toF_finRange, map_sum, rawCell]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [smul_one_single, map_smul, Lin_one]

theorem CbND {G : Type} [Group G] [DecidableEq G] {n : ℕ} (g : G) (f : Fin (n + 1) → G) :
    Cbm n (Nm n (Dm n (Finsupp.single (g, f) 1))) = rawCell f := by
  rw [Dm_single, map_sum, map_sum, rawCell]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [smul_one_single, map_smul, map_smul, show barFace k (g, f) = ((barFace k (g, f)).1,
    (barFace k (g, f)).2) from rfl, CbN, face_nerve]

theorem rawCell_deg {G : Type} [Group G] [DecidableEq G] {n : ℕ} (f : Fin (n + 1) → G)
    (h : ¬ ∀ i, f i ≠ 1) : rawCell f = 0 := by
  rw [← CbND 1 f, deg_kill _ _ h, map_zero]

theorem cell_chain {G : Type} [Group G] [DecidableEq G] (n : ℕ) (z : NBarElem G (n + 1) →₀ ℤ) :
    CellDm n (Cbm (n + 1) z) = Cbm n (Nm n (Dm n (Im (n + 1) z))) := by
  have : (CellDm (G := G) n).comp (Cbm (n + 1)) = (Cbm n).comp ((Nm n).comp ((Dm n).comp (Im (n + 1)))) := by
    refine ext1 _ _ (fun e => ?_)
    simp only [LinearMap.comp_apply]
    rw [Cbm_single, CellDm_single, Im_single, CbND]
  simpa using LinearMap.congr_fun this z

noncomputable def Secm {G : Type} [Group G] (n : ℕ) :
    (CellBG G n →₀ ℤ) →ₗ[ℤ] (NBarElem G n →₀ ℤ) := Lin (fun c : CellBG G n => [((1 : ℤ), ((1 : G), c))])

theorem CbSec {G : Type} [Group G] (n : ℕ) (y : CellBG G n →₀ ℤ) : Cbm n (Secm n y) = y := by
  have : (Cbm (G := G) n).comp (Secm n) = LinearMap.id := by
    refine ext1 _ _ (fun e => ?_)
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [Secm, Lin_one, toF_one, Cbm_single]
  simpa using LinearMap.congr_fun this y

theorem toF_coinvMap {G : Type} [Group G] (n : ℕ) (x : Chain (NBarElem G n)) :
    toF (coinvMap n x) = Cbm n (toF x) := by
  unfold coinvMap
  rw [toF_lift]
  rfl

theorem toF_cellBGDiff {G : Type} [Group G] [DecidableEq G] (n : ℕ) (x : Chain (CellBG G (n + 1))) :
    toF (cellBGDiff n x) = CellDm n (toF x) := by
  unfold cellBGDiff
  rw [toF_lift]
  rfl

theorem part2a {G : Type} [Group G] [DecidableEq G] (n : ℕ) (x : Chain (NBarElem G (n + 1))) :
    ChainEquiv (cellBGDiff n (coinvMap (n + 1) x)) (coinvMap n (nbarDiff n x)) := by
  rw [equiv_iff, toF_cellBGDiff, toF_coinvMap, toF_coinvMap, toF_nbarDiff, cell_chain]

theorem part2b {G : Type} [Group G] [DecidableEq G] (n : ℕ) (y : Chain (CellBG G n)) :
    ChainEquiv (coinvMap n (coinvSec n y)) y := by
  rw [equiv_iff, toF_coinvMap]
  unfold coinvSec
  rw [toF_lift]
  exact CbSec n _

theorem part2c {G : Type} [Group G] [DecidableEq G] (n : ℕ) (h : G) (x : Chain (NBarElem G n)) :
    ChainEquiv (coinvMap n (nbarAct n h x)) (coinvMap n x) := by
  rw [equiv_iff, toF_coinvMap, toF_coinvMap]
  unfold nbarAct
  rw [toF_lift]
  generalize toF x = y
  have : (Cbm (G := G) n).comp (Lin (fun e : NBarElem G n => [((1 : ℤ), (h * e.1, e.2))])) = Cbm n := by
    refine ext1 _ _ (fun e => ?_)
    simp only [LinearMap.comp_apply]
    rw [Lin_one, toF_one, Cbm_single, Cbm_single]
  simpa using LinearMap.congr_fun this y

theorem part2d {G : Type} [Group G] [DecidableEq G] (n : ℕ) (y : Chain (CellBG G (n + 2))) :
    ChainEquiv (cellBGDiff n (cellBGDiff (n + 1) y)) [] := by
  rw [equiv_iff, toF_cellBGDiff, toF_cellBGDiff, toF_nil, ← CbSec (n + 2) (toF y), cell_chain,
    cell_chain, ← chainN, dd, map_zero, map_zero]

theorem bdry_inv (𝔾 : Strict2Group) (h : 𝔾.H) : 𝔾.bdry h⁻¹ = (𝔾.bdry h)⁻¹ := by
  have := 𝔾.bdry_mul h h⁻¹
  rw [mul_inv_cancel, 𝔾.bdry_one] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

theorem df0 (𝔾 : Strict2Group) (t : Duskin2 𝔾) : duskinFace2 𝔾 0 t = t.2.1 := rfl
theorem df1 (𝔾 : Strict2Group) (t : Duskin2 𝔾) : duskinFace2 𝔾 1 t = 𝔾.bdry t.2.2 * t.1 * t.2.1 := rfl
theorem df2 (𝔾 : Strict2Group) (t : Duskin2 𝔾) : duskinFace2 𝔾 2 t = t.1 := rfl

theorem part3a (𝔾 : Strict2Group) (t : Duskin3 𝔾) :
    duskinFace2 𝔾 0 (duskinFace3 𝔾 1 t) = duskinFace2 𝔾 0 (duskinFace3 𝔾 0 t) ∧
    duskinFace2 𝔾 0 (duskinFace3 𝔾 2 t) = duskinFace2 𝔾 1 (duskinFace3 𝔾 0 t) ∧
    duskinFace2 𝔾 0 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 0 t) ∧
    duskinFace2 𝔾 1 (duskinFace3 𝔾 2 t) = duskinFace2 𝔾 1 (duskinFace3 𝔾 1 t) ∧
    duskinFace2 𝔾 1 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 1 t) ∧
    duskinFace2 𝔾 2 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 2 t) := by
  obtain ⟨g1, g2, g3, h012, h123, h023⟩ := t
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  show 𝔾.bdry (h023 * h012 * (𝔾.act g1 h123)⁻¹) * g1 * (𝔾.bdry h123 * g2 * g3) =
    𝔾.bdry h023 * (𝔾.bdry h012 * g1 * g2) * g3
  rw [𝔾.bdry_mul, 𝔾.bdry_mul, bdry_inv, 𝔾.equivar]
  group

theorem s0 : signInt 0 = 1 := rfl
theorem s1 : signInt 1 = -1 := rfl
theorem s2 : signInt 2 = 1 := rfl
theorem s3 : signInt 3 = -1 := rfl

noncomputable def D1m (𝔾 : Strict2Group) : (DuskinCell1 𝔾 →₀ ℤ) →ₗ[ℤ] (Unit →₀ ℤ) :=
  Lin (fun _ : DuskinCell1 𝔾 => [((1 : ℤ), ()), (-1, ())])

theorem D1m_zero (𝔾 : Strict2Group) (y : DuskinCell1 𝔾 →₀ ℤ) : D1m 𝔾 y = 0 := by
  have : D1m 𝔾 = 0 := by
    refine ext1 _ _ (fun e => ?_)
    rw [D1m, Lin_one, toF_cons, toF_cons, toF_nil, LinearMap.zero_apply, add_zero,
      ← Finsupp.single_add]
    simp
  rw [this, LinearMap.zero_apply]

theorem part3b (𝔾 : Strict2Group) (x : Chain (DuskinCell1 𝔾)) : ChainEquiv (duskinDiff1 𝔾 x) [] := by
  rw [equiv_iff, toF_nil]
  unfold duskinDiff1
  rw [toF_lift]
  exact D1m_zero 𝔾 _

noncomputable def P1 (𝔾 : Strict2Group) (g : 𝔾.G) : DuskinCell1 𝔾 →₀ ℤ := toF (duskinProj1Raw 𝔾 g)

theorem P1_one (𝔾 : Strict2Group) : P1 𝔾 1 = 0 := by
  unfold P1 duskinProj1Raw
  simp [toF_nil]

noncomputable def raw2 (𝔾 : Strict2Group) (t : Duskin2 𝔾) : DuskinCell1 𝔾 →₀ ℤ :=
  P1 𝔾 (duskinFace2 𝔾 0 t) - P1 𝔾 (duskinFace2 𝔾 1 t) + P1 𝔾 (duskinFace2 𝔾 2 t)

noncomputable def D2m (𝔾 : Strict2Group) : (DuskinCell2 𝔾 →₀ ℤ) →ₗ[ℤ] (DuskinCell1 𝔾 →₀ ℤ) :=
  Lin (fun c : DuskinCell2 𝔾 => liftChain (duskinProj1Raw 𝔾)
      ((List.finRange 3).map (fun k => (signInt k.val, duskinFace2 𝔾 k c.1))))

theorem D2m_single (𝔾 : Strict2Group) (c : DuskinCell2 𝔾) :
    D2m 𝔾 (Finsupp.single c 1) = raw2 𝔾 c.1 := by
  rw [D2m, Lin_one, toF_lift, toF_finRange, map_sum, Fin.sum_univ_three]
  simp only [smul_one_single _ (signInt _), map_smul, Lin_one, raw2, P1]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, s0, s1, s2]
  simp only [one_smul, neg_smul, ← sub_eq_add_neg]

theorem D2m_proj (𝔾 : Strict2Group) (t : Duskin2 𝔾) :
    D2m 𝔾 (toF (duskinProj2Raw 𝔾 t)) = raw2 𝔾 t := by
  unfold duskinProj2Raw
  split_ifs with h
  · rw [toF_one, D2m_single]
  · rw [toF_nil, map_zero]
    obtain ⟨g1, g2, h0⟩ := t
    simp only [raw2, df0, df1, df2]
    by_cases hh : h0 = 1 <;> by_cases hg1 : g1 = 1 <;> by_cases hg2 : g2 = 1 <;>
      simp_all [𝔾.bdry_one, P1_one]

noncomputable def D3m (𝔾 : Strict2Group) : (DuskinCell3 𝔾 →₀ ℤ) →ₗ[ℤ] (DuskinCell2 𝔾 →₀ ℤ) :=
  Lin (fun c : DuskinCell3 𝔾 => liftChain (duskinProj2Raw 𝔾)
      ((List.finRange 4).map (fun k => (signInt k.val, duskinFace3 𝔾 k c.1))))

theorem dd23 (𝔾 : Strict2Group) (y : DuskinCell3 𝔾 →₀ ℤ) : D2m 𝔾 (D3m 𝔾 y) = 0 := by
  have : (D2m 𝔾).comp (D3m 𝔾) = 0 := by
    refine ext1 _ _ (fun c => ?_)
    rw [LinearMap.comp_apply, LinearMap.zero_apply, D3m, Lin_one, toF_lift, toF_finRange, map_sum,
      map_sum, Fin.sum_univ_four]
    simp only [smul_one_single _ (signInt _), map_smul, Lin_one, D2m_proj]
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := part3a 𝔾 c.1
    simp only [raw2]
    rw [i1, i2, i3, i4, i5, i6]
    have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, v3, s0, s1, s2, s3]
    abel
  rw [← LinearMap.comp_apply, this, LinearMap.zero_apply]

theorem part3c (𝔾 : Strict2Group) (x : Chain (DuskinCell2 𝔾)) :
    ChainEquiv (duskinDiff1 𝔾 (duskinDiff2 𝔾 x)) [] := part3b 𝔾 _

theorem part3d (𝔾 : Strict2Group) (x : Chain (DuskinCell3 𝔾)) :
    ChainEquiv (duskinDiff2 𝔾 (duskinDiff3 𝔾 x)) [] := by
  rw [equiv_iff, toF_nil]
  unfold duskinDiff2 duskinDiff3
  rw [toF_lift, toF_lift]
  exact dd23 𝔾 _

theorem injMod_single {α β : Type} [DecidableEq α] [DecidableEq β] (φ : α → β)
    (hφ : Function.Injective φ) : InjectiveMod (liftChain (fun a => [((1 : ℤ), φ a)])) := by
  apply injMod_of
  classical
  let Gi : β → Chain α := fun b => if h : ∃ a, φ a = b then [((1 : ℤ), h.choose)] else []
  have hl : (Lin Gi).comp (Lin (fun a => [((1 : ℤ), φ a)])) = LinearMap.id := by
    refine ext1 _ _ (fun a => ?_)
    have hex : ∃ a', φ a' = φ a := ⟨a, rfl⟩
    rw [LinearMap.comp_apply, Lin_one, toF_one, Lin_one, LinearMap.id_apply]
    simp only [Gi, dif_pos hex]
    rw [toF_one, hφ hex.choose_spec]
  intro y1 y2 h
  have := congrArg (Lin Gi) h
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hl, LinearMap.id_apply,
    LinearMap.id_apply] at this

theorem surjMod_of {α β : Type} [DecidableEq β] (F : α → Chain β)
    (h : ∀ b, ∃ a, toF (F a) = Finsupp.single b 1) : SurjectiveMod (liftChain F) := by
  choose ψ hψ using h
  intro y
  refine ⟨y.map (fun p => (p.1, ψ p.2)), ?_⟩
  rw [equiv_iff]
  induction y with
  | nil => rfl
  | cons p y ih =>
    obtain ⟨k, b⟩ := p
    rw [List.map_cons, liftChain, toF_append, toF_scale, ih, hψ, toF_cons, Finsupp.smul_single,
      smul_eq_mul, mul_one]

def pr2 {α : Type} (a b : α) : Fin 2 → α := fun i => if i.val = 0 then a else b

def pr3 {α : Type} (a b c : α) : Fin 3 → α :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

theorem nf2 {G : Type} [Group G] (a b : G) :
    nerveFace (0 : Fin 3) (pr2 a b) = (fun _ => b) ∧ nerveFace (1 : Fin 3) (pr2 a b) = (fun _ => a * b) ∧
    nerveFace (2 : Fin 3) (pr2 a b) = (fun _ => a) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem nf3 {G : Type} [Group G] (a b c : G) :
    nerveFace (0 : Fin 4) (pr3 a b c) = pr2 b c ∧ nerveFace (1 : Fin 4) (pr3 a b c) = pr2 (a * b) c ∧
    nerveFace (2 : Fin 4) (pr3 a b c) = pr2 a (b * c) ∧ nerveFace (3 : Fin 4) (pr3 a b c) = pr2 a b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem toF_cellDiff_cpr {G : Type} [Group G] [DecidableEq G] {n : ℕ} (f : Fin (n + 1) → G) :
    CellDm n (toF (cellBGProjRaw f)) = rawCell f := by
  by_cases h : ∀ i, f i ≠ 1
  · rw [cpr_pos f h, toF_one, CellDm_single]
  · rw [cpr_neg f h, toF_nil, map_zero, rawCell_deg f h]

theorem rawCell2 {G : Type} [Group G] [DecidableEq G] (a b : G) :
    rawCell (pr2 a b) = toF (cellBGProjRaw (fun _ : Fin 1 => b)) -
      toF (cellBGProjRaw (fun _ : Fin 1 => a * b)) + toF (cellBGProjRaw (fun _ : Fin 1 => a)) := by
  obtain ⟨e0, e1, e2⟩ := nf2 a b
  rw [rawCell, Fin.sum_univ_three, e0, e1, e2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, s0, s1, s2, one_smul, neg_smul, ← sub_eq_add_neg]

theorem rawCell3 {G : Type} [Group G] [DecidableEq G] (a b c : G) :
    rawCell (pr3 a b c) = toF (cellBGProjRaw (pr2 b c)) - toF (cellBGProjRaw (pr2 (a * b) c)) +
      toF (cellBGProjRaw (pr2 a (b * c))) - toF (cellBGProjRaw (pr2 a b)) := by
  obtain ⟨e0, e1, e2, e3⟩ := nf3 a b c
  rw [rawCell, Fin.sum_univ_four, e0, e1, e2, e3]
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, v3, s0, s1, s2, s3, one_smul, neg_smul,
    ← sub_eq_add_neg]

theorem toF_via {α β : Type} (f : Chain α → Chain β) (hf : ∃ F : α → Chain β, f = liftChain F)
    (l : Chain α) : toF (f l) = Lin (fun a => f [((1 : ℤ), a)]) (toF l) := by
  obtain ⟨F, rfl⟩ := hf
  rw [toF_lift]
  congr 1
  refine ext1 _ _ (fun a => ?_)
  rw [Lin_one, Lin_one, liftChain, liftChain, List.append_nil, toF_scale, one_smul]

theorem D3m_single (𝔾 : Strict2Group) (c : DuskinCell3 𝔾) :
    D3m 𝔾 (Finsupp.single c 1) = toF (duskinProj2Raw 𝔾 (duskinFace3 𝔾 0 c.1)) -
      toF (duskinProj2Raw 𝔾 (duskinFace3 𝔾 1 c.1)) + toF (duskinProj2Raw 𝔾 (duskinFace3 𝔾 2 c.1)) -
      toF (duskinProj2Raw 𝔾 (duskinFace3 𝔾 3 c.1)) := by
  rw [D3m, Lin_one, toF_lift, toF_finRange, map_sum, Fin.sum_univ_four]
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [smul_one_single _ (signInt _), map_smul, Lin_one]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, v3, s0, s1, s2, s3, one_smul, neg_smul,
    ← sub_eq_add_neg]

theorem g1_basis (G : Type) [Group G] [DecidableEq G] (g : G) :
    Lin (fun a => groupToBG1 G [((1 : ℤ), a)]) (P1 (Strict2Group.ofGroup G) g) =
      toF (cellBGProjRaw (fun _ : Fin 1 => g)) := by
  unfold P1 duskinProj1Raw
  split_ifs with h
  · rw [toF_one, Lin_one]
    unfold cellBGProjRaw
    split
    · simp only [groupToBG1, liftChain, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, mul_one]
      try rfl
    · rename_i hn _
      exact absurd (fun _ => h) hn
  · rw [toF_nil, map_zero]
    unfold cellBGProjRaw
    split
    · rename_i hp _
      exact absurd (hp 0) h
    · rfl

theorem g2_basis (G : Type) [Group G] [DecidableEq G] (t : Duskin2 (Strict2Group.ofGroup G)) :
    Lin (fun a => groupToBG2 G [((1 : ℤ), a)]) (toF (duskinProj2Raw _ t)) =
      toF (cellBGProjRaw (pr2 t.1 t.2.1)) := by
  unfold duskinProj2Raw
  split_ifs with h
  · have hp : ∀ i, pr2 t.1 t.2.1 i ≠ 1 := by
      intro i
      fin_cases i
      · exact fun e => h.1 ⟨e, rfl⟩
      · exact fun e => h.2 ⟨e, rfl⟩
    rw [toF_one, Lin_one, cpr_pos _ hp]
    try rfl
  · have hn : ¬ ∀ i, pr2 t.1 t.2.1 i ≠ 1 := by
      intro hall
      apply h
      exact ⟨fun e => hall 0 e.1, fun e => hall 1 e.1⟩
    rw [toF_nil, map_zero, cpr_neg _ hn, toF_nil]
    exact rfl

theorem part4a1 (G : Type) [Group G] [DecidableEq G] (x : Chain (DuskinCell2 (Strict2Group.ofGroup G))) :
    ChainEquiv (groupToBG1 G (duskinDiff2 (Strict2Group.ofGroup G) x))
      (cellBGDiff 1 (groupToBG2 G x)) := by
  rw [equiv_iff, toF_via (groupToBG1 G) ⟨_, rfl⟩, toF_cellBGDiff, toF_via (groupToBG2 G) ⟨_, rfl⟩]
  unfold duskinDiff2
  rw [toF_lift]
  generalize toF x = y
  change (Lin _).comp (D2m _) y = (CellDm 1).comp (Lin _) y
  congr 1
  refine ext1 _ _ (fun c => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D2m_single, Lin_one, raw2, map_add, map_sub]
  erw [g1_basis G (duskinFace2 (Strict2Group.ofGroup G) 0 c.1),
    g1_basis G (duskinFace2 (Strict2Group.ofGroup G) 1 c.1),
    g1_basis G (duskinFace2 (Strict2Group.ofGroup G) 2 c.1)]
  obtain ⟨⟨a, b, u⟩, hc⟩ := c
  have hcell : toF (groupToBG2 G [((1 : ℤ), ⟨(a, b, u), hc⟩)]) =
      toF (cellBGProjRaw (pr2 (@id G a) (@id G b))) := by
    have := g2_basis G (a, b, u)
    rw [duskinProj2Raw, dif_pos hc, toF_one, Lin_one] at this
    exact this
  have hR : CellDm 1 (toF (cellBGProjRaw (pr2 (@id G a) (@id G b)))) =
      toF (cellBGProjRaw (fun _ : Fin 1 => (@id G b))) -
        toF (cellBGProjRaw (fun _ : Fin 1 => (1 : G) * (@id G a) * (@id G b))) +
        toF (cellBGProjRaw (fun _ : Fin 1 => (@id G a))) := by
    rw [toF_cellDiff_cpr, rawCell2, one_mul]
  rw [hcell]
  exact hR.symm

theorem part4a2 (G : Type) [Group G] [DecidableEq G] (x : Chain (DuskinCell3 (Strict2Group.ofGroup G))) :
    ChainEquiv (groupToBG2 G (duskinDiff3 (Strict2Group.ofGroup G) x))
      (cellBGDiff 2 (groupToBG3 G x)) := by
  rw [equiv_iff, toF_via (groupToBG2 G) ⟨_, rfl⟩, toF_cellBGDiff, toF_via (groupToBG3 G) ⟨_, rfl⟩]
  unfold duskinDiff3
  rw [toF_lift]
  generalize toF x = y
  change (Lin _).comp (D3m _) y = (CellDm 2).comp (Lin _) y
  congr 1
  refine ext1 _ _ (fun c => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D3m_single, Lin_one]
  simp only [map_add, map_sub]
  erw [g2_basis G (duskinFace3 (Strict2Group.ofGroup G) 0 c.1),
    g2_basis G (duskinFace3 (Strict2Group.ofGroup G) 1 c.1),
    g2_basis G (duskinFace3 (Strict2Group.ofGroup G) 2 c.1),
    g2_basis G (duskinFace3 (Strict2Group.ofGroup G) 3 c.1)]
  obtain ⟨⟨a, b, d, u1, u2, u3⟩, hc⟩ := c
  have hcell : toF (groupToBG3 G [((1 : ℤ), ⟨(a, b, d, u1, u2, u3), hc⟩)]) =
      toF (cellBGProjRaw (pr3 (@id G a) (@id G b) (@id G d))) := by
    rw [cpr_pos]
    · simp only [groupToBG3, liftChain, List.map_cons, List.map_nil, List.nil_append, mul_one,
        List.append_nil]
      try rfl
  have hR : CellDm 2 (toF (cellBGProjRaw (pr3 (@id G a) (@id G b) (@id G d)))) =
      toF (cellBGProjRaw (pr2 (@id G b) (@id G d))) -
        toF (cellBGProjRaw (pr2 ((1 : G) * (@id G a) * (@id G b)) (@id G d))) +
        toF (cellBGProjRaw (pr2 (@id G a) ((1 : G) * (@id G b) * (@id G d)))) -
        toF (cellBGProjRaw (pr2 (@id G a) (@id G b))) := by
    rw [toF_cellDiff_cpr, rawCell3, one_mul, one_mul]
  rw [hcell]
  exact hR.symm

theorem part4a3 (G : Type) [Group G] [DecidableEq G] :
    InjectiveMod (groupToBG1 G) ∧ SurjectiveMod (groupToBG1 G) := by
  constructor
  · refine injMod_single _ ?_
    intro c c' h
    apply Subtype.ext
    have := congrArg (fun z : CellBG G 1 => z.1 0) h
    exact this
  · apply surjMod_of
    intro b
    refine ⟨⟨b.1 0, b.2 0⟩, ?_⟩
    rw [toF_one]
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i
    rfl

theorem part4a4 (G : Type) [Group G] [DecidableEq G] :
    InjectiveMod (groupToBG2 G) ∧ SurjectiveMod (groupToBG2 G) := by
  constructor
  · refine injMod_single _ ?_
    intro c c' h
    have h0 := congrArg (fun z : CellBG G 2 => z.1 0) h
    have h1 := congrArg (fun z : CellBG G 2 => z.1 1) h
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at h0 h1
    apply Subtype.ext
    exact Prod.ext h0 (Prod.ext h1 rfl)
  · apply surjMod_of
    intro b
    refine ⟨⟨(b.1 0, b.1 1, ()), fun h => b.2 0 h.1, fun h => b.2 1 h.1⟩, ?_⟩
    rw [toF_one]
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl

theorem part4a5 (G : Type) [Group G] [DecidableEq G] :
    InjectiveMod (groupToBG3 G) ∧ SurjectiveMod (groupToBG3 G) := by
  constructor
  · refine injMod_single _ ?_
    intro c c' h
    have h0 := congrArg (fun z : CellBG G 3 => z.1 0) h
    have h1 := congrArg (fun z : CellBG G 3 => z.1 1) h
    have h2 := congrArg (fun z : CellBG G 3 => z.1 2) h
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h0 h1 h2
    apply Subtype.ext
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Subsingleton.elim (α := Unit × Unit × Unit) _ _)))
  · apply surjMod_of
    intro b
    refine ⟨⟨(b.1 0, b.1 1, b.1 2, (), (), ()), fun h => b.2 0 h.1, fun h => b.2 1 h.1,
      fun h => b.2 2 h.1⟩, ?_⟩
    rw [toF_one]
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl

theorem ep2_basis (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
    (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂)
    (t : Duskin2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)) :
    Lin (fun a => extProj2 G₁ G₂ act h1 h2 h3 [((1 : ℤ), a)]) (toF (duskinProj2Raw _ t)) =
      toF (cellBGProjRaw (pr2 (@id G₁ t.1) (@id G₁ t.2.1))) := by
  unfold duskinProj2Raw
  split_ifs with h
  · rw [toF_one, Lin_one]
    simp only [extProj2, liftChain, List.append_nil]
    rw [toF_scale, one_smul]
    rfl
  · rw [toF_nil, map_zero]
    have hn : ¬ ∀ i, pr2 (@id G₁ t.1) (@id G₁ t.2.1) i ≠ 1 := by
      intro hall
      apply h
      exact ⟨fun e => hall 0 e.1, fun e => hall 1 e.1⟩
    rw [cpr_neg _ hn, toF_nil]

theorem part4b1 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
    (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂) (x) :
    ChainEquiv (extProj2 G₁ G₂ act h1 h2 h3
          (duskinDiff3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) x))
        (cellBGDiff 2 (extProj3 G₁ G₂ act h1 h2 h3 x)) := by
  rw [equiv_iff, toF_via (extProj2 G₁ G₂ act h1 h2 h3) ⟨_, rfl⟩, toF_cellBGDiff,
    toF_via (extProj3 G₁ G₂ act h1 h2 h3) ⟨_, rfl⟩]
  unfold duskinDiff3
  rw [toF_lift]
  generalize toF x = y
  change (Lin _).comp (D3m _) y = (CellDm 2).comp (Lin _) y
  congr 1
  refine ext1 _ _ (fun c => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D3m_single, Lin_one]
  simp only [map_add, map_sub]
  erw [ep2_basis G₁ G₂ act h1 h2 h3 (duskinFace3 _ 0 c.1),
    ep2_basis G₁ G₂ act h1 h2 h3 (duskinFace3 _ 1 c.1),
    ep2_basis G₁ G₂ act h1 h2 h3 (duskinFace3 _ 2 c.1),
    ep2_basis G₁ G₂ act h1 h2 h3 (duskinFace3 _ 3 c.1)]
  obtain ⟨⟨a, b, d, u1, u2, u3⟩, hc⟩ := c
  have hcell : toF (extProj3 G₁ G₂ act h1 h2 h3 [((1 : ℤ), ⟨(a, b, d, u1, u2, u3), hc⟩)]) =
      toF (cellBGProjRaw (pr3 (@id G₁ a) (@id G₁ b) (@id G₁ d))) := by
    simp only [extProj3, liftChain, List.append_nil]
    rw [toF_scale, one_smul]
    rfl
  have hR : CellDm 2 (toF (cellBGProjRaw (pr3 (@id G₁ a) (@id G₁ b) (@id G₁ d)))) =
      toF (cellBGProjRaw (pr2 (@id G₁ b) (@id G₁ d))) -
        toF (cellBGProjRaw (pr2 ((1 : G₁) * (@id G₁ a) * (@id G₁ b)) (@id G₁ d))) +
        toF (cellBGProjRaw (pr2 (@id G₁ a) ((1 : G₁) * (@id G₁ b) * (@id G₁ d)))) -
        toF (cellBGProjRaw (pr2 (@id G₁ a) (@id G₁ b))) := by
    rw [toF_cellDiff_cpr, rawCell3, one_mul, one_mul]
  rw [hcell]
  exact hR.symm

theorem part4b2 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
    (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂) (x) :
    ChainEquiv (duskinDiff2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
          (extIncl2 G₁ G₂ act h1 h2 h3 x)) [] := by
  rw [equiv_iff, toF_nil]
  unfold duskinDiff2
  rw [toF_lift, toF_via (extIncl2 G₁ G₂ act h1 h2 h3) ⟨_, rfl⟩]
  generalize toF x = y
  change (D2m _).comp (Lin _) y = 0
  have : (D2m _).comp (Lin (fun a => extIncl2 G₁ G₂ act h1 h2 h3 [((1 : ℤ), a)])) = 0 := by
    refine ext1 _ _ (fun c => ?_)
    rw [LinearMap.comp_apply, LinearMap.zero_apply, Lin_one]
    simp only [extIncl2, liftChain, List.append_nil, List.map_cons, List.map_nil, mul_one]
    rw [toF_one, D2m_single]
    have hb : ∀ h, (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3).bdry h = 1 := fun _ => rfl
    simp [raw2, df0, df1, df2, hb, P1_one]
    exact P1_one _
  rw [this, LinearMap.zero_apply]

theorem part4b3 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
    (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂) (x) :
    ChainEquiv (duskinDiff3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
          (extIncl3 G₁ G₂ act h1 h2 h3 x))
        (extIncl2 G₁ G₂ act h1 h2 h3 (k2Diff3 G₂ x)) := by
  rw [equiv_iff]
  unfold duskinDiff3
  rw [toF_lift, toF_via (extIncl3 G₁ G₂ act h1 h2 h3) ⟨_, rfl⟩,
    toF_via (extIncl2 G₁ G₂ act h1 h2 h3) ⟨_, rfl⟩, toF_via (k2Diff3 G₂) ⟨_, rfl⟩]
  generalize toF x = y
  change (D3m _).comp (Lin _) y = (Lin _).comp (Lin _) y
  congr 1
  refine ext1 _ _ (fun c => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Lin_one, Lin_one]
  have hb : ∀ h, (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3).bdry h = 1 := fun _ => rfl
  have EI2s : ∀ (z : G₂) (hz : z ≠ 1),
      Lin (fun a => extIncl2 G₁ G₂ act h1 h2 h3 [((1 : ℤ), a)]) (Finsupp.single ⟨z, hz⟩ 1) =
        toF (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) (1, 1, z)) := by
    intro z hz
    rw [Lin_one, duskinProj2Raw, dif_pos ⟨fun h => hz h.2, fun h => hz h.2⟩]
    simp only [extIncl2, liftChain, List.append_nil, List.map_cons, List.map_nil, mul_one]
  have R1 : toF (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) (1, 1, 1)) = 0 := by
    rw [duskinProj2Raw, dif_neg (fun h => h.1 ⟨rfl, rfl⟩), toF_nil]
  obtain ⟨⟨a, b⟩, ha, hb'⟩ := c
  have hL : toF (extIncl3 G₁ G₂ act h1 h2 h3 [((1 : ℤ), ⟨(a, b), ha, hb'⟩)]) =
      Finsupp.single ⟨((1 : G₁), (1 : G₁), (1 : G₁), a, a * b, b),
        fun h => ha h.2.1, fun h => ha h.2.1, fun h => hb' h.2.2⟩ 1 := by
    simp only [extIncl3, liftChain, List.append_nil, List.map_cons, List.map_nil, mul_one]
    rw [toF_one]
    exact rfl
  rw [hL, D3m_single]
  have f1 : duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) 1
      ((1 : G₁), (1 : G₁), (1 : G₁), a, a * b, b) = (1, 1, b) := by
    refine Prod.ext ?_ rfl
    show (1 : G₁) * 1 * 1 = 1
    simp
  have f2 : duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) 2
      ((1 : G₁), (1 : G₁), (1 : G₁), a, a * b, b) = (1, 1, 1) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (1 : G₁) * 1 * 1 = 1
      simp
    · show b * a * (act 1 (a * b))⁻¹ = (1 : G₂)
      rw [h1, mul_comm b a, mul_inv_cancel]
  rw [f1, f2, R1]
  have hk : toF (k2Diff3 G₂ [((1 : ℤ), ⟨(a, b), ha, hb'⟩)]) =
      toF (if h : a * b ≠ 1 then [((1 : ℤ), (⟨a * b, h⟩ : K2Cell2 G₂))] else []) +
        ((-1 : ℤ) • Finsupp.single (⟨b, hb'⟩ : K2Cell2 G₂) 1 +
          (-1 : ℤ) • Finsupp.single (⟨a, ha⟩ : K2Cell2 G₂) 1) := by
    simp only [k2Diff3, liftChain, List.append_nil]
    rw [toF_scale, one_smul, toF_append, toF_cons, toF_cons, toF_nil, add_zero,
      smul_one_single _ (-1), smul_one_single _ (-1)]
  rw [hk, map_add, map_add, map_smul, map_smul, EI2s, EI2s]
  have e0 : duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) 0
      ((1 : G₁), (1 : G₁), (1 : G₁), a, a * b, b) = (1, 1, a * b) := rfl
  have e3 : duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) 3
      ((1 : G₁), (1 : G₁), (1 : G₁), a, a * b, b) = (1, 1, a) := rfl
  rw [e0, e3]
  by_cases hab : a * b = 1
  · have R1' : toF (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
        (1, 1, a * b)) = 0 := by
      rw [duskinProj2Raw, dif_neg (fun h => h.1 ⟨rfl, hab⟩), toF_nil]
    rw [dif_neg (not_not.mpr hab), toF_nil, map_zero]
    erw [R1']
    simp only [neg_smul, one_smul]
    abel
  · rw [dif_pos hab, toF_one, EI2s]
    simp only [neg_smul, one_smul]
    abel

theorem part4b4 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
    (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂) (x) :
    ChainEquiv (extProj2 G₁ G₂ act h1 h2 h3 (extIncl2 G₁ G₂ act h1 h2 h3 x)) [] := by
  rw [equiv_iff, toF_nil, toF_via (extProj2 G₁ G₂ act h1 h2 h3) ⟨_, rfl⟩,
    toF_via (extIncl2 G₁ G₂ act h1 h2 h3) ⟨_, rfl⟩]
  generalize toF x = y
  change (Lin _).comp (Lin _) y = 0
  have : (Lin (fun a => extProj2 G₁ G₂ act h1 h2 h3 [((1 : ℤ), a)])).comp
      (Lin (fun a => extIncl2 G₁ G₂ act h1 h2 h3 [((1 : ℤ), a)])) = 0 := by
    refine ext1 _ _ (fun c => ?_)
    rw [LinearMap.comp_apply, LinearMap.zero_apply, Lin_one]
    simp only [extIncl2, liftChain, List.append_nil, List.map_cons, List.map_nil, mul_one]
    rw [toF_one, Lin_one]
    simp only [extProj2, liftChain, List.append_nil]
    rw [toF_scale, one_smul]
    unfold cellBGProjRaw
    split
    · rename_i hp _
      exact absurd rfl (hp 0)
    · rfl
  rw [this, LinearMap.zero_apply]

theorem part4b5 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
    (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂) (x) :
    ChainEquiv (extProj3 G₁ G₂ act h1 h2 h3 (extIncl3 G₁ G₂ act h1 h2 h3 x)) [] := by
  rw [equiv_iff, toF_nil, toF_via (extProj3 G₁ G₂ act h1 h2 h3) ⟨_, rfl⟩,
    toF_via (extIncl3 G₁ G₂ act h1 h2 h3) ⟨_, rfl⟩]
  generalize toF x = y
  change (Lin _).comp (Lin _) y = 0
  have : (Lin (fun a => extProj3 G₁ G₂ act h1 h2 h3 [((1 : ℤ), a)])).comp
      (Lin (fun a => extIncl3 G₁ G₂ act h1 h2 h3 [((1 : ℤ), a)])) = 0 := by
    refine ext1 _ _ (fun c => ?_)
    rw [LinearMap.comp_apply, LinearMap.zero_apply, Lin_one]
    simp only [extIncl3, liftChain, List.append_nil, List.map_cons, List.map_nil, mul_one]
    rw [toF_one, Lin_one]
    simp only [extProj3, liftChain, List.append_nil]
    rw [toF_scale, one_smul]
    unfold cellBGProjRaw
    split
    · rename_i hp _
      exact absurd rfl (hp 0)
    · rfl
  rw [this, LinearMap.zero_apply]

theorem part4b6 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
    (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂) :
    SurjectiveMod (extProj2 G₁ G₂ act h1 h2 h3) := by
  apply surjMod_of
  intro b
  refine ⟨⟨(b.1 0, b.1 1, 1), fun h => b.2 0 h.1, fun h => b.2 1 h.1⟩, ?_⟩
  unfold cellBGProjRaw
  split
  · rw [toF_one]
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  · rename_i hn _
    exfalso
    apply hn
    intro i
    fin_cases i
    · exact b.2 0
    · exact b.2 1

theorem part4b7 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
    (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂) :
    SurjectiveMod (extProj3 G₁ G₂ act h1 h2 h3) := by
  apply surjMod_of
  intro b
  refine ⟨⟨(b.1 0, b.1 1, b.1 2, 1, 1, 1), fun h => b.2 0 h.1, fun h => b.2 1 h.1,
    fun h => b.2 2 h.1⟩, ?_⟩
  unfold cellBGProjRaw
  split
  · rw [toF_one]
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  · rename_i hn _
    exfalso
    apply hn
    intro i
    fin_cases i
    · exact b.2 0
    · exact b.2 1
    · exact b.2 2

theorem part4b8 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
    (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂) :
    InjectiveMod (extIncl2 G₁ G₂ act h1 h2 h3) := by
  refine injMod_single _ ?_
  intro c c' h
  apply Subtype.ext
  exact congrArg (fun z : DuskinCell2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) => z.1.2.2) h

theorem part4b9 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
    (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂) :
    InjectiveMod (extIncl3 G₁ G₂ act h1 h2 h3) := by
  refine injMod_single _ ?_
  intro c c' h
  apply Subtype.ext
  exact Prod.ext
    (congrArg (fun z : DuskinCell3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) => z.1.2.2.2.1) h)
    (congrArg (fun z : DuskinCell3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) => z.1.2.2.2.2.2) h)

end X211W4G

theorem OMA.solution : type_of% @OMA.S_mo_310633.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _
    exact ⟨X211W4G.part1a, X211W4G.part1b, X211W4G.part1c, X211W4G.part1d, X211W4G.part1e,
      X211W4G.part1f, X211W4G.part1g, X211W4G.part1h, X211W4G.part1i⟩
  · intro G _ _
    exact ⟨X211W4G.part2a, X211W4G.part2b, X211W4G.part2c, X211W4G.part2d⟩
  · intro 𝔾
    exact ⟨X211W4G.part3a 𝔾, X211W4G.part3b 𝔾, X211W4G.part3c 𝔾, X211W4G.part3d 𝔾⟩
  · intro G _ _
    exact ⟨X211W4G.part4a1 G, X211W4G.part4a2 G, X211W4G.part4a3 G, X211W4G.part4a4 G,
      X211W4G.part4a5 G⟩
  · intro G₁ G₂ _ _ _ _ act h1 h2 h3
    exact ⟨X211W4G.part4b1 G₁ G₂ act h1 h2 h3, X211W4G.part4b2 G₁ G₂ act h1 h2 h3,
      X211W4G.part4b3 G₁ G₂ act h1 h2 h3, X211W4G.part4b4 G₁ G₂ act h1 h2 h3,
      X211W4G.part4b5 G₁ G₂ act h1 h2 h3, X211W4G.part4b6 G₁ G₂ act h1 h2 h3,
      X211W4G.part4b7 G₁ G₂ act h1 h2 h3, X211W4G.part4b8 G₁ G₂ act h1 h2 h3,
      X211W4G.part4b9 G₁ G₂ act h1 h2 h3⟩
