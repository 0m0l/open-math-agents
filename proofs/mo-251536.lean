import OMAStatements.S_mo_251536
import Mathlib

-- Problem: mo-251536
-- Upstream: https://mathoverflow.net/questions/251536
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_251536
namespace OMA.Aux_mo_251536

def E {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨2*i.val, by omega⟩
def O {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨2*i.val+1, by omega⟩

variable {X : Type} [DecidableEq X]

lemma counts (n : ℕ) (x : Fin (2*n) → X) (a : X) :
    altMap n x a = (∑ i : Fin n, if x (O i) = a then (1:ℤ) else 0) -
      ∑ i : Fin n, if x (E i) = a then (1:ℤ) else 0 := by
  induction n with
  | zero => simp [altMap]
  | succ n ih =>
    rw [altMap, ih, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := n)]
    simp only [O, E, Fin.val_castSucc, Fin.val_last]
    exact (show ∀ a b c d : ℤ, a-b+c-d = a+c-(b+d) by intros; omega) _ _ _ _

def extend (n : ℕ) (x : Fin (2*n) → X) (b c : X) (i : Fin (2*(n+1))) :=
  if h : i.val < 2*n then x ⟨i.val,h⟩ else if i.val = 2*n then b else c

lemma step (n : ℕ) (x : Fin (2*n) → X) (b c a : X) :
    altMap (n+1) (extend n x b c) a =
    altMap n x a + (if c = a then 1 else 0) - (if b = a then 1 else 0) := by
  rw [altMap]
  simp [extend]

lemma realize (z : X) (L : List (X × ℤ)) :
    ∃ n x, ∀ a, altMap n x a = evalFree L a - (if z = a then augFree L else 0) := by
  induction L with
  | nil => exact ⟨0, fun _ => z, by simp [altMap, evalFree, augFree]⟩
  | cons p L ih =>
    obtain ⟨b,c⟩ := p
    induction c using Int.induction_on with
    | zero => simpa [evalFree, augFree] using ih
    | succ i h =>
      obtain ⟨n,x,h⟩ := h
      refine ⟨n+1, extend n x z b, fun a => ?_⟩
      rw [step, h, evalFree, evalFree, augFree, augFree]
      split_ifs <;> omega
    | pred i h =>
      obtain ⟨n,x,h⟩ := h
      refine ⟨n+1, extend n x b z, fun a => ?_⟩
      rw [step, h, evalFree, evalFree, augFree, augFree]
      split_ifs <;> omega

lemma total (L : List (X × ℤ)) (s : Finset X) (h : ∀ p ∈ L, p.1 ∈ s) :
    ∑ a ∈ s, evalFree L a = augFree L := by
  induction L with
  | nil => simp [evalFree, augFree]
  | cons p L ih =>
    obtain ⟨b,c⟩ := p
    have hb : b ∈ s := h (b,c) (by simp)
    simp only [evalFree, augFree, Finset.sum_add_distrib, ih (fun p hp => h p (by simp [hp]))]
    simp [hb]

lemma balance (n : ℕ) (x : Fin (2*n) → X) (s : Finset X) (h : ∀ i, x i ∈ s) :
    ∑ a ∈ s, altMap n x a = 0 := by
  induction n with
  | zero => simp [altMap]
  | succ n ih =>
    simp only [altMap, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [ih _ (fun i => h _)]
    simp [h]

variable {G : Type} [Group G] {n : ℕ}

lemma commiff (x : G) : InCommutatorSubgroup G x ↔ Abelianization.of x = 1 := by
  constructor
  · intro h
    induction h with
    | comm x y => simp only [map_mul, map_inv]; simp [mul_assoc]
    | one => exact map_one _
    | mul _ _ i j => simp [i,j]
    | inv _ i => simp [i]
  · intro h
    change x ∈ (Abelianization.of : G →* Abelianization G).ker at h
    rw [Abelianization.ker_of, commutator_eq_closure] at h
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a,b,rfl⟩ := hx
      exact .comm a b
    | one => exact .one
    | mul _ _ _ _ i j => exact .mul i j
    | inv _ _ i => exact .inv i

def weight (g : Fin (2*n) → G) : Abelianization G :=
  (∏ i : Fin n, Abelianization.of (g (O i))) / ∏ i : Fin n, Abelianization.of (g (E i))

lemma prodWeight (n : ℕ) (g : Fin (2*n) → G) :
    Abelianization.of (altProd n g) = weight g := by
  induction n with
  | zero => simp [weight, altProd]
  | succ n ih =>
    rw [altProd, map_mul, ih, map_mul, map_inv]
    unfold weight
    rw [Fin.prod_univ_castSucc (n := n), Fin.prod_univ_castSucc (n := n)]
    simp only [E,O,Fin.val_castSucc,Fin.val_last]
    simp only [div_eq_mul_inv, mul_inv_rev]
    exact (show ∀ a b c d : Abelianization G, a*b*(c*d) = a*d*(c*b) by intros; ac_rfl) _ _ _ _

lemma wm (f g : Fin (2*n) → G) : weight (f*g) = weight f * weight g := by
  simp only [weight, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  exact mul_div_mul_comm _ _ _ _

lemma inside {g : Fin (2*n) → G} (h : InStrictFiberSubgroup G n g) : weight g = 1 := by
  induction h with
  | diag σ g h =>
    unfold weight
    apply div_eq_one.mpr
    exact (Finset.prod_congr rfl (fun i _ => congrArg Abelianization.of (h i))).trans
      (σ.prod_comp (fun j => Abelianization.of (g (E j))))
  | one => simp [weight]
  | @mul a b _ _ i j => exact (wm a b).trans (by simp [i,j])
  | @inv a _ i =>
    change weight a⁻¹ = 1
    have t := wm a a⁻¹
    rw [i, one_mul, mul_inv_cancel] at t
    rw [← t]
    simp [weight]

lemma eo (i j : Fin n) : E i ≠ O j := by
  simp only [E,O, ne_eq, Fin.mk.injEq]
  omega

lemma ee (i j : Fin n) : E i = E j ↔ i = j := by
  simp [E, Fin.ext_iff]

lemma oo (i j : Fin n) : O i = O j ↔ i = j := by
  simp [O, Fin.ext_iff]

def pair (i j : Fin n) (x : G) (k : Fin (2*n)) :=
  if k = E i ∨ k = O j then x else 1

lemma paired (i j : Fin n) (x : G) : InStrictFiberSubgroup G n (pair i j x) := by
  apply InStrictFiberSubgroup.diag (Equiv.swap j i)
  intro k
  change pair i j x (O k) = pair i j x (E (Equiv.swap j i k))
  have hs : Equiv.swap j i k = i ↔ k = j := by
    rw [← Equiv.eq_symm_apply]
    simp
  simp [pair, eo, Ne.symm (eo i k), ee, oo, hs]

def single (i : Fin n) (x : G) (k : Fin (2*n)) := if k = E i then x else 1

lemma isolated (i j : Fin n) (hne : i ≠ j) {x : G} (h : InCommutatorSubgroup G x) :
    InStrictFiberSubgroup G n (single i x) := by
  induction h with
  | one =>
    convert (InStrictFiberSubgroup.one (G := G) (n := n)) using 1
    funext k
    simp [single]
  | mul _ _ a b =>
    convert InStrictFiberSubgroup.mul a b using 1
    ext k
    by_cases h : k = E i <;> simp [single,h]
  | inv _ a =>
    convert InStrictFiberSubgroup.inv a using 1
    ext k
    by_cases h : k = E i <;> simp [single,h]
  | comm x y =>
    have a := paired i i x
    have b := paired i j y
    convert InStrictFiberSubgroup.mul (.mul (.mul a b) (.inv a)) (.inv b) using 1
    funext k
    by_cases hk : k = E i
    · simp [pair, single, hk]
    by_cases hi : k = O i
    · simp [pair, single, hi, oo, hne, Ne.symm (eo i i)]
    simp [pair, single, hk, hi]

lemma move (i : Fin n) (k : Fin (2*n)) (hk : k ≠ E i) (x : G) :
    ∃ f, InStrictFiberSubgroup G n f ∧ f k = x ∧ ∀ l, l ≠ k → l ≠ E i → f l = 1 := by
  let j : Fin n := ⟨k.val / 2, by omega⟩
  have cases : k = O j ∨ k = E j := by
    simp only [O,E,j,Fin.ext_iff]
    omega
  clear_value j
  rcases cases with rfl | rfl
  · exact ⟨_, paired i j x, by simp [pair], fun l a b => by simp [pair,a,b]⟩
  · by_cases h : j = i
    · exact (hk (congrArg E h)).elim
    refine ⟨_, .mul (paired j i x) (.inv (paired i i x)), ?_, ?_⟩
    · simp [pair, ee, eo, h]
    · intro l a b
      simp [pair,a,b]


lemma reduce (i j : Fin n) (hne : i ≠ j) (s : Finset (Fin (2*n))) (g : Fin (2*n) → G)
    (hw : weight g = 1) (hs : ∀ k, k ∉ s → k ≠ E i → g k = 1) :
    InStrictFiberSubgroup G n g := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have he : g = single i (g (E i)) := by
      funext k
      by_cases h : k = E i
      · simp [single,h]
      simp [single,h,hs k (by simp) h]
    rw [he] at hw ⊢
    apply isolated i j hne
    rw [commiff]
    simpa [weight, single, fun k => (eo i k).symm, ee, apply_ite Abelianization.of] using hw
  | @insert k s _ ih =>
    by_cases hk : k = E i
    · exact ih g hw (fun l a b => hs l (by simp [hk,a,b]) b)
    obtain ⟨f,hf,fx,rest⟩ := move i k hk (g k)
    have h := ih (g*f⁻¹) ((wm _ _).trans (by
      rw [hw, one_mul]; exact inside (InStrictFiberSubgroup.inv hf))) (by
        intro l a b
        by_cases e : l = k
        · simp [e,fx]
        simp [rest l e b, hs l (by simp [e,a]) b])
    have u : InStrictFiberSubgroup G n (g*f⁻¹*f) := .mul h hf
    simpa using u

lemma equalOne {g : Fin (2*1) → G} (h : InStrictFiberSubgroup G 1 g) :
    g (O (0 : Fin 1)) = g (E (0 : Fin 1)) := by
  induction h with
  | diag σ g h =>
    have t : g (O (0 : Fin 1)) = g (E (σ 0)) := h 0
    rwa [Subsingleton.elim (σ 0) 0] at t
  | one => rfl
  | mul _ _ a b => exact congrArg₂ (· * ·) a b
  | inv _ a => exact congrArg Inv.inv a

end OMA.Aux_mo_251536
open OMA.Aux_mo_251536

theorem OMA.solution : type_of% @OMA.S_mo_251536.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ n x
    constructor
    · intro h
      let f := fun i : Fin n => x (O i)
      let g := fun i : Fin n => x (E i)
      have e : ∀ a, Nonempty ({i // f i = a} ≃ {i // g i = a}) := by
        intro a
        refine ⟨Fintype.equivOfCardEq ?_⟩
        rw [Fintype.card_subtype, Fintype.card_subtype]
        have t := h a
        rw [counts, sub_eq_zero] at t
        simpa [f,g] using t
      let σ := fun a => Classical.choice (e a)
      exact ⟨Equiv.ofFiberEquiv σ, fun i => (Equiv.ofFiberEquiv_map σ i).symm⟩
    · rintro ⟨σ,h⟩ a
      rw [counts, sub_eq_zero]
      exact (Finset.sum_congr rfl (fun i _ => congrArg (fun b => if b = a then (1:ℤ) else 0)
        (h i))).trans (σ.sum_comp (fun j => if x (E j) = a then (1:ℤ) else 0))
  · intro X _ n z
    constructor
    · intro x y h
      funext i
      simpa [stab,i.isLt] using congrFun h ⟨i.val,by omega⟩
    · intro x a
      rw [altMap]
      simp [stab]
  · intro X _ L
    constructor
    · intro h
      cases L with
      | nil => exact ⟨0, Fin.elim0, by simp [altMap,evalFree]⟩
      | cons p L =>
        obtain ⟨n,x,t⟩ := realize p.1 (p::L)
        exact ⟨n,x,fun a => by simpa [h] using t a⟩
    · rintro ⟨n,x,h⟩
      let s := (L.map Prod.fst).toFinset ∪ Finset.univ.image x
      rw [← total L s (by intro p hp; exact Finset.mem_union_left _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨p,hp,rfl⟩))), ← funext h]
      exact balance n x s (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem x
        (Finset.mem_univ i)))
  · intro G _ n g h
    rw [commiff, prodWeight]
    exact inside h
  · intro G _
    constructor
    · intro h x y
      let c := x*y*x⁻¹*y⁻¹
      let g : Fin (2*1) → G := fun k => if k.val = 0 then 1 else c
      have t : altProd 1 g = c := by simp [altProd,g]
      have u := equalOne (h g (t.symm ▸ (show InCommutatorSubgroup G c from .comm x y)))
      have v : x*y*x⁻¹*y⁻¹ = 1 := by simpa [g,O,E,c] using u
      exact mul_inv_eq_iff_eq_mul.mp (by simpa using mul_inv_eq_iff_eq_mul.mp v)
    · intro h g hg
      have z : ∀ a : G, InCommutatorSubgroup G a → a = 1 := by
        intro a ha
        induction ha with
        | comm x y => rw [h x y, mul_assoc y x, mul_inv_cancel, mul_one, mul_inv_cancel]
        | one => rfl
        | mul _ _ a b => simp [a,b]
        | inv _ a => simp [a]
      apply InStrictFiberSubgroup.diag (Equiv.refl _)
      intro i
      rw [Subsingleton.elim i (0 : Fin 1)]
      have t := z _ hg
      simp [altProd] at t
      exact (inv_mul_eq_one.mp t).symm
  · intro G _ n hn g
    rw [commiff, prodWeight]
    exact ⟨inside, fun h => reduce ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
      Finset.univ g h (by simp)⟩

