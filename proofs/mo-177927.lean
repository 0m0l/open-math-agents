import OMAStatements.S_mo_177927
import Mathlib

namespace OMA.P177927
open OMA.S_mo_177927

def IsAut {n : ℕ} (f : Equiv.Perm (Vertex n)) : Prop :=
  ∀ x y, (subdivision n).Adj (f x) (f y) ↔ (subdivision n).Adj x y

theorem adj_lr {n : ℕ} (i : Fin n) (e : Edge n) :
    (subdivision n).Adj (.inl i) (.inr e) ↔ i ∈ e.val := Iff.rfl
theorem adj_rl {n : ℕ} (i : Fin n) (e : Edge n) :
    (subdivision n).Adj (.inr e) (.inl i) ↔ i ∈ e.val := Iff.rfl
theorem nadj_ll {n : ℕ} (i j : Fin n) : ¬ (subdivision n).Adj (.inl i) (.inl j) := fun h => h
theorem nadj_rr {n : ℕ} (e e' : Edge n) : ¬ (subdivision n).Adj (.inr e) (.inr e') := fun h => h

def pr {n : ℕ} (i k : Fin n) (h : i ≠ k) : Edge n := ⟨{i, k}, Finset.card_pair h⟩

theorem edge_ne {n : ℕ} (e : Edge n) : ∃ a, a ∈ e.val :=
  Finset.card_pos.mp (by rw [e.prop]; norm_num)

theorem img_r {n : ℕ} (f : Equiv.Perm (Vertex n)) (hf : IsAut f) {x y : Vertex n} {j : Fin n}
    (hfx : f x = .inl j) (hxy : (subdivision n).Adj x y) : ∃ e, f y = .inr e := by
  have h1 := (hf x y).mpr hxy
  rw [hfx] at h1
  rcases h : f y with k | e
  · rw [h] at h1; exact absurd h1 (nadj_ll _ _)
  · exact ⟨e, rfl⟩

theorem img_l {n : ℕ} (f : Equiv.Perm (Vertex n)) (hf : IsAut f) {x y : Vertex n} {e : Edge n}
    (hfx : f x = .inr e) (hxy : (subdivision n).Adj x y) : ∃ j, f y = .inl j := by
  have h1 := (hf x y).mpr hxy
  rw [hfx] at h1
  rcases h : f y with k | e'
  · exact ⟨k, rfl⟩
  · rw [h] at h1; exact absurd h1 (nadj_rr _ _)

theorem classify {n : ℕ} (f : Equiv.Perm (Vertex n)) (hf : IsAut f) :
    (∀ i, ∃ j, f (.inl i) = .inl j) ∨
      ((∀ i, ∃ e, f (.inl i) = .inr e) ∧ (∀ e, ∃ i, f (.inr e) = .inl i)) := by
  by_cases h : ∃ i j, f (.inl i) = .inl j
  · left
    obtain ⟨i, j, hij⟩ := h
    intro k
    by_cases hk : k = i
    · subst hk; exact ⟨j, hij⟩
    · obtain ⟨e', he'⟩ := img_r f hf (y := .inr (pr i k (Ne.symm hk))) hij
        ((adj_lr _ _).mpr (by simp [pr]))
      exact img_l f hf (y := .inl k) he' ((adj_rl _ _).mpr (by simp [pr]))
  · right
    push Not at h
    have hr : ∀ i, ∃ e, f (.inl i) = .inr e := fun i => by
      rcases hfi : f (.inl i) with j | e
      · exact absurd hfi (h i j)
      · exact ⟨e, rfl⟩
    refine ⟨hr, fun e => ?_⟩
    obtain ⟨a, ha⟩ := edge_ne e
    obtain ⟨e'', he''⟩ := hr a
    exact img_l f hf (y := .inr e) he'' ((adj_lr _ _).mpr ha)

theorem preserve {n : ℕ} (f : Equiv.Perm (Vertex n)) (hf : IsAut f)
    (h : ∀ i, ∃ j, f (.inl i) = .inl j) : ∃ p : Equiv.Perm (Fin n), f = lift p := by
  choose q hq using h
  have hinj : Function.Injective q := fun a b hab => by
    have h2 : f (.inl a) = f (.inl b) := by rw [hq a, hq b, hab]
    exact Sum.inl_injective (f.injective h2)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective q hinj.bijective_of_finite
  refine ⟨p, Equiv.ext (fun x => ?_)⟩
  rcases x with i | e
  · rw [hq i]; rfl
  · obtain ⟨a, ha⟩ := edge_ne e
    obtain ⟨e', he'⟩ := img_r f hf (y := .inr e) (hq a) ((adj_lr _ _).mpr ha)
    rw [he']
    show Sum.inr e' = Sum.inr (edgePerm p e)
    congr 1
    apply Subtype.ext
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      have h3 := (hf (.inl b) (.inr e)).mpr ((adj_lr _ _).mpr hb)
      rw [hq b, he'] at h3
      exact (adj_lr _ _).mp h3
    · show e'.val.card ≤ (e.val.map p.toEmbedding).card
      rw [e'.prop, Finset.card_map, e.prop]

theorem lift_aut {n : ℕ} (p : Equiv.Perm (Fin n)) : IsAut (lift p) := by
  intro x y
  rcases x with i | e <;> rcases y with j | e'
  · exact Iff.rfl
  · show p i ∈ (e'.val.map p.toEmbedding) ↔ i ∈ e'.val
    simp
  · show p j ∈ (e.val.map p.toEmbedding) ↔ j ∈ e.val
    simp
  · exact Iff.rfl

def liftHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Vertex n) where
  toFun := lift
  map_one' := by
    refine Equiv.ext (fun x => ?_)
    rcases x with i | e
    · rfl
    · show Sum.inr (edgePerm 1 e) = Sum.inr e
      congr 1; apply Subtype.ext; ext a; simp [edgePerm, Finset.mem_map_equiv]; exact Iff.rfl
  map_mul' := by
    intro p q
    refine Equiv.ext (fun x => ?_)
    rcases x with i | e
    · rfl
    · show Sum.inr (edgePerm (p * q) e) = Sum.inr (edgePerm p (edgePerm q e))
      congr 1; apply Subtype.ext; ext a; simp [edgePerm, Finset.mem_map_equiv, Equiv.Perm.mul_def]
      constructor
      · rintro ⟨b, hb, rfl⟩; simpa using hb
      · intro h; exact ⟨_, h, by simp⟩

theorem lift_inj {n : ℕ} : Function.Injective (liftHom n) := by
  intro p q h
  ext i
  have h2 : (Sum.inl (p i) : Vertex n) = Sum.inl (q i) :=
    congrArg (fun g : Equiv.Perm (Vertex n) => g (.inl i)) h
  exact congrArg Fin.val (Sum.inl_injective h2)

theorem lift_mem_closure {n : ℕ} (p : Equiv.Perm (Fin n)) :
    lift p ∈ Subgroup.closure (swaps n) := by
  have hp : p ∈ Subgroup.closure {σ : Equiv.Perm (Fin n) | σ.IsSwap} := by
    rw [Equiv.Perm.closure_isSwap]; trivial
  have h2 : liftHom n p ∈ (Subgroup.closure {σ : Equiv.Perm (Fin n) | σ.IsSwap}).map (liftHom n) :=
    Subgroup.mem_map_of_mem _ hp
  rw [MonoidHom.map_closure] at h2
  refine Subgroup.closure_mono ?_ h2
  rintro _ ⟨σ, ⟨x, y, _, rfl⟩, rfl⟩
  exact ⟨(x, y), rfl⟩

theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem not_swap {n : ℕ} (hn : n ≠ 3) (hn0 : n ≠ 0) (f : Equiv.Perm (Vertex n))
    (h1 : ∀ i, ∃ e, f (.inl i) = .inr e) (h2 : ∀ e, ∃ i, f (.inr e) = .inl i) : False := by
  choose a ha using h1
  choose b hb using h2
  have ia : Function.Injective a := fun x y hxy => by
    have : f (.inl x) = f (.inl y) := by rw [ha, ha, hxy]
    exact Sum.inl_injective (f.injective this)
  have ib : Function.Injective b := fun x y hxy => by
    have : f (.inr x) = f (.inr y) := by rw [hb, hb, hxy]
    exact Sum.inr_injective (f.injective this)
  have c1 := Fintype.card_le_of_injective a ia
  have c2 := Fintype.card_le_of_injective b ib
  rw [card_edge, Fintype.card_fin] at c1 c2
  have heq : n.choose 2 = n := le_antisymm c2 c1
  rw [Nat.choose_two_right] at heq
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · interval_cases n <;> simp_all
  · have hm : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
    have hd := Nat.div_add_mod (n * (n - 1)) 2
    have hr := Nat.mod_lt (n * (n - 1)) (by norm_num : 2 > 0)
    rw [heq] at hd
    omega

theorem classify' {n : ℕ} (hn : n ≠ 3) (f : Equiv.Perm (Vertex n)) (hf : IsAut f) :
    ∃ p : Equiv.Perm (Fin n), f = lift p := by
  rcases classify f hf with h | ⟨h1, h2⟩
  · exact preserve f hf h
  · by_cases hn0 : n = 0
    · subst hn0
      refine ⟨1, Equiv.ext (fun x => ?_)⟩
      rcases x with i | e
      · exact i.elim0
      · exfalso
        obtain ⟨a, _⟩ := edge_ne e
        exact a.elim0
    · exact (not_swap hn hn0 f h1 h2).elim

theorem aut_eq_range {n : ℕ} (hn : n ≠ 3) : automorphisms n = (liftHom n).range := by
  ext f
  constructor
  · intro hf
    obtain ⟨p, rfl⟩ := classify' hn f hf
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact lift_aut p

def opp (i : Fin 3) : Edge 3 :=
  ⟨Finset.univ.erase i, by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl⟩

def miss (e : Edge 3) : Fin 3 :=
  if (0 : Fin 3) ∉ e.val then 0 else if (1 : Fin 3) ∉ e.val then 1 else 2

def g3 : Vertex 3 → Vertex 3
  | .inl i => .inr (opp i)
  | .inr e => .inl (miss e)

theorem g3_inv : Function.Involutive g3 := by
  intro x; revert x; decide +kernel

theorem miss_opp : ∀ (i : Fin 3) (e : Edge 3), miss e ∈ (opp i).val ↔ i ∈ e.val := by
  decide +kernel

def f3 : Equiv.Perm (Vertex 3) := g3_inv.toPerm

theorem f3_aut : IsAut f3 := by
  intro x y
  rcases x with i | e <;> rcases y with j | e'
  · exact Iff.rfl
  · exact miss_opp i e'
  · exact miss_opp j e
  · exact Iff.rfl

theorem f3_sq : f3 * f3 = 1 := Equiv.ext (fun x => g3_inv x)

theorem aut_mul {n : ℕ} (f g : Equiv.Perm (Vertex n)) (hf : IsAut f) (hg : IsAut g) :
    IsAut (f * g) := fun x y => (hf (g x) (g y)).trans (hg x y)

theorem classify3 (g : Equiv.Perm (Vertex 3)) (hg : IsAut g) :
    ∃ p : Equiv.Perm (Fin 3), g = lift p ∨ g = f3 * lift p := by
  rcases classify g hg with h | ⟨h1, _⟩
  · obtain ⟨p, hp⟩ := preserve g hg h
    exact ⟨p, Or.inl hp⟩
  · have hpres : ∀ i, ∃ j, (f3 * g) (.inl i) = .inl j := fun i => by
      obtain ⟨e, he⟩ := h1 i
      exact ⟨miss e, by rw [Equiv.Perm.mul_apply, he]; rfl⟩
    obtain ⟨p, hp⟩ := preserve (f3 * g) (aut_mul f3 g f3_aut hg) hpres
    refine ⟨p, Or.inr ?_⟩
    rw [← hp, ← mul_assoc, f3_sq, one_mul]

end OMA.P177927

open OMA.S_mo_177927 OMA.P177927 in
theorem OMA.solution : type_of% @OMA.S_mo_177927.main := by
  refine ⟨fun n hn => ?_, ⟨f3, fun i => ⟨(opp i).prop, rfl⟩, f3_sq, ?_⟩, fun n => ?_⟩
  · apply le_antisymm
    · intro f hf
      obtain ⟨p, rfl⟩ := classify' hn f hf
      exact lift_mem_closure p
    · rw [Subgroup.closure_le]
      rintro _ ⟨⟨x, y⟩, rfl⟩
      exact lift_aut _
  · apply le_antisymm
    · intro g hg
      obtain ⟨p, hp | hp⟩ := classify3 g hg
      · rw [hp]
        exact Subgroup.closure_mono (Set.subset_insert _ _) (lift_mem_closure p)
      · rw [hp]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
          (Subgroup.closure_mono (Set.subset_insert _ _) (lift_mem_closure p))
    · rw [Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | ⟨⟨x, y⟩, rfl⟩
      · exact f3_aut
      · exact lift_aut _
  · split_ifs with h3
    · subst h3
      let Φ : Equiv.Perm (Fin 3) × Bool → OMA.S_mo_177927.automorphisms 3 := fun pb =>
        if pb.2 then ⟨f3 * lift pb.1, aut_mul _ _ f3_aut (lift_aut _)⟩ else ⟨lift pb.1, lift_aut _⟩
      have hΦ : Function.Bijective Φ := by
        constructor
        · rintro ⟨p, b⟩ ⟨q, c⟩ h
          have hv := congrArg Subtype.val h
          have key : ∀ (p q : Equiv.Perm (Fin 3)), lift p ≠ f3 * lift q := by
            intro p q hpq
            have := congrArg (fun g : Equiv.Perm (OMA.S_mo_177927.Vertex 3) => g (.inl 0)) hpq
            simp only [Equiv.Perm.mul_apply] at this
            exact Sum.inl_ne_inr this
          cases b <;> cases c <;> simp only [Φ, if_true, if_false, Bool.false_eq_true] at hv
          · rw [lift_inj hv]
          · exact absurd hv (key p q)
          · exact absurd hv.symm (key q p)
          · rw [lift_inj (mul_left_cancel hv)]
        · rintro ⟨g, hg⟩
          obtain ⟨p, hp | hp⟩ := classify3 g hg
          · exact ⟨(p, false), Subtype.ext (by simp [Φ, hp])⟩
          · exact ⟨(p, true), Subtype.ext (by simp [Φ, hp])⟩
      rw [← Nat.card_eq_of_bijective Φ hΦ, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_fin, Fintype.card_bool]
      rfl
    · rw [aut_eq_range h3, Nat.card_congr (MonoidHom.ofInjective lift_inj).toEquiv.symm,
        Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
