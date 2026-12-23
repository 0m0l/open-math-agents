import OMAStatements.S_mo_165280

open OMA.S_mo_165280
open Filter Subgroup
open scoped commutatorElement

namespace OMA.P_mo_165280

abbrev F := FreeGroup Bool
def a : F := FreeGroup.of false
def t : F := FreeGroup.of true
def lamp {G : Type*} [Group G] (a t : G) (i : ℤ) := t ^ i * a * (t ^ i)⁻¹

def shift : Multiplicative ℤ →* Equiv.Perm ℤ where
  toFun x := Equiv.addLeft x.toAdd
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [Equiv.Perm.mul_apply, add_assoc]

def ev (m : ℕ) : F →* Equiv.Perm ℤ :=
  FreeGroup.lift (fun b : Bool => if b then shift (Multiplicative.ofAdd 1)
    else Equiv.swap 0 (m + 1 : ℤ))

lemma ev_lamp (m : ℕ) (i : ℤ) :
    ev m (lamp a t i) = Equiv.swap i (i + m + 1) := by
  simp only [lamp, map_mul, map_inv, map_zpow, ev, a, t, FreeGroup.lift_apply_of,
    Bool.false_eq_true, if_false, if_true, ← Equiv.swap_apply_apply, ← map_zpow]
  congr 1 <;> simp [shift, add_assoc]

def N : Subgroup F where
  carrier := {x | ∀ᶠ m in atTop, ev m x = 1}
  one_mem' := by simp
  mul_mem' hx hy := by filter_upwards [hx, hy] with m hm hn; simp [hm, hn]
  inv_mem' hx := by filter_upwards [hx] with m hm; simp [hm]

instance : N.Normal where
  conj_mem x hx g := by
    change ∀ᶠ m in atTop, ev m (g * x * g⁻¹) = 1
    filter_upwards [hx] with m hm
    simp [hm]

abbrev G := F ⧸ N
def q : F →* G := QuotientGroup.mk' N
lemma qs : Function.Surjective q := QuotientGroup.mk'_surjective N
lemma qe (x : F) : q x = 1 ↔ ∀ᶠ m in atTop, ev m x = 1 :=
  QuotientGroup.eq_one_iff x

lemma qev (x y : F) (h : q x = q y) : ∀ᶠ m in atTop, ev m x = ev m y := by
  have h' := (qe (x * y⁻¹)).mp (by simp [h])
  filter_upwards [h'] with m hm
  exact mul_inv_eq_one.mp (by simpa using hm)

lemma swapComm (i j d : ℤ) (hij : i ≠ j) (h₁ : i + d ≠ j)
    (h₂ : j + d ≠ i) : Commute (Equiv.swap i (i+d)) (Equiv.swap j (j+d)) := by
  show _ * _ = _ * _
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma lampsComm (i j : ℤ) : Commute (lamp (q a) (q t) i) (lamp (q a) (q t) j) := by
  by_cases hij : i = j
  · subst j; exact Commute.refl _
  have h : q (⁅lamp a t i, lamp a t j⁆) = 1 := by
    apply (qe _).mpr
    filter_upwards [eventually_gt_atTop (i-j).natAbs, eventually_gt_atTop (j-i).natAbs] with m hm hn
    rw [map_commutatorElement, ev_lamp, ev_lamp, commutatorElement_eq_one_iff_commute]
    simpa only [add_assoc] using swapComm i j (m+1) hij (by omega) (by omega)
  simpa [map_commutatorElement, lamp, commutatorElement_eq_one_iff_commute] using h

lemma lampsSq (i : ℤ) : lamp (q a) (q t) i ^ 2 = 1 := by
  have h : q (lamp a t i ^ 2) = 1 := by
    apply (qe _).mpr
    exact Eventually.of_forall fun m => by simp [ev_lamp, pow_two]
  simpa [lamp] using h

lemma generated : closure (Set.range fun b : Bool => q (FreeGroup.of b)) = ⊤ := by
  apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mp
  convert qs using 1
  ext x
  exact (FreeGroup.lift_unique q (fun _ => rfl)).symm

lemma notFP : ¬ Group.IsFinitelyPresented G := by
  intro h
  obtain ⟨n, f, fs, S, Sf, Se⟩ := h.out
  let p : FreeGroup (Fin n) →* F := FreeGroup.lift (fun i => Function.surjInv qs (f (FreeGroup.of i)))
  let r : F →* FreeGroup (Fin n) := FreeGroup.lift (fun i => Function.surjInv fs (q (FreeGroup.of i)))
  have hp : q.comp p = f := by ext i; simp [p, Function.surjInv_eq]
  have hr : f.comp r = q := by ext i; simp [r, Function.surjInv_eq]
  have hS : ∀ᶠ m in atTop, ∀ x ∈ S, ev m (p x) = 1 := Sf.eventually_all.mpr (fun x hx => by
    apply (qe _).mp
    have hx' : x ∈ f.ker := Se ▸ subset_normalClosure hx
    exact DFunLike.congr_fun hp x ▸ hx')
  have hR : ∀ᶠ m in atTop, ∀ b : Bool, ev m (p (r (FreeGroup.of b))) = ev m (FreeGroup.of b) :=
    eventually_all.mpr (fun b => qev _ _ (by
      change (q.comp p) (r (FreeGroup.of b)) = _
      rw [hp]; exact DFunLike.congr_fun hr _))
  obtain ⟨m, hm, hrm⟩ := (hS.and hR).exists
  have hk : f.ker ≤ ((ev m).comp p).ker := by
    rw [← Se]
    exact normalClosure_le_normal hm
  have he : ((ev m).comp p).comp r = ev m := by ext b x; exact congrArg (fun f : Equiv.Perm ℤ => f x) (hrm b)
  have ha : q (⁅lamp a t 0, lamp a t (m+1)⁆) = 1 := by
    simpa [map_commutatorElement, lamp, commutatorElement_eq_one_iff_commute] using lampsComm 0 (m+1)
  have hbad : ev m (⁅lamp a t 0, lamp a t (m+1)⁆) = 1 := by
    rw [← he]
    apply hk
    change (f.comp r) _ = 1
    rwa [hr]
  rw [map_commutatorElement, ev_lamp, ev_lamp, commutatorElement_eq_one_iff_mul_comm] at hbad
  have hh := congrArg (fun f : Equiv.Perm ℤ => f 0) hbad
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at hh
  split_ifs at hh <;> omega

end OMA.P_mo_165280

open OMA.P_mo_165280 in
theorem OMA.solution : type_of% @OMA.S_mo_165280.main := by
  let s := Set.range (lamp (q a) (q t))
  let H := closure s
  have ha : q a ∈ H := subset_closure ⟨0, by simp [lamp]⟩
  have ht : q t ∈ normalizer (H : Set G) := by
    apply normalizer_le_normalizer_closure s
    rw [mem_normalizer_iff_conj_image_eq]
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i+1, by simp [lamp, MulAut.conj_apply, zpow_add]; group⟩
    · rintro ⟨i, rfl⟩
      exact ⟨lamp (q a) (q t) (i-1), ⟨i-1, rfl⟩,
        by simp [lamp, MulAut.conj_apply, zpow_sub]; group⟩
  have hn : H.Normal := normalizer_eq_top_iff.mp (by
    rw [eq_top_iff, ← generated, closure_le]
    rintro _ ⟨b, rfl⟩
    cases b
    · exact H.le_normalizer ha
    · exact ht)
  letI : IsMulCommutative H := isMulCommutative_closure (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact lampsComm i j)
  have hc : commutator G ≤ H := hn.commutator_le_of_self_sup_commutative_eq_top (by
    rw [eq_top_iff, ← generated, closure_le]
    rintro _ ⟨b,rfl⟩
    cases b
    · exact (le_sup_left : H ≤ H ⊔ zpowers (q t)) ha
    · exact (le_sup_right : zpowers (q t) ≤ H ⊔ zpowers (q t)) (mem_zpowers _)) (inferInstance : IsMulCommutative (zpowers (q t)))
  have hs : ∀ x ∈ H, x ^ 2 = 1 := by
    intro x hx
    induction hx using closure_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact lampsSq i
    | one => simp
    | inv x hx ih => simp [inv_pow, ih]
    | mul x y hx hy ihx ihy =>
      have hxy : Commute x y := congrArg Subtype.val (mul_comm' (⟨x,hx⟩ : H) ⟨y,hy⟩)
      rw [hxy.mul_pow, ihx, ihy, mul_one]
  refine ⟨G, inferInstance, Group.fg_of_surjective qs, notFP, ?_, ?_⟩
  · intro x hx y hy
    exact congrArg Subtype.val (mul_comm' (⟨x,hc hx⟩ : H) ⟨y,hc hy⟩)
  · intro n hn g hg
    refine ⟨2, by decide, ?_⟩
    rw [hs g (hc (by
      rw [← top_lowerCentralSeries_one]
      exact Subgroup.lowerCentralSeries_antitone ⊤ hn hg))]
    exact one_mem _
