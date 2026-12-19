import FormalConjectures.GreensOpenProblems.«53»

-- Problem: Green's Open Problem 53
-- Upstream: FormalConjectures/GreensOpenProblems/53.lean (Green53.green_53)
-- Credit: @bdilouya

/-!
For every d we partition a binary space into 258 classes. Each class has a sumset
missing a point of every affine subspace of codimension at most d.

Write each block as a bit and a suffix. Flipping all the first bits reverses every
score. Even if we edit d blocks, we still cannot get the sum of two points in
the same extreme class. Those edits let us meet any d linear constraints.

For the central region use a different set of forbidden differences. Choose a
table of steps hitting every affine subspace in question. For every short word,
at least half the blocks separate distinct formal prefix parities by their
suffixes. Thus along each possible simple path, independent suffix signs give
a product of small-ball bounds. With 128 scores, some choice excludes all long
central paths. Short odd cycles are already excluded by separation. Two more
colors therefore suffice.

See also Jaber and Kumar, arXiv:2606.07918, for positive special cases.
Related work on the integer Katznelson problem, Hexagon 2612.01885v1
(submitted by Ryan Alweiss), also uses random steps, scores and control of
paths. Here we work in exponent two and need to hit every affine translate.
We distinguish prefixes by parity and use different obstructions for the
extreme and central classes. We make no assertion about Problem 52.
-/

namespace BlockPartition
open scoped BigOperators
noncomputable section
open scoped Classical
abbrev F := ZMod 2
abbrev Bits (b : ℕ) := Fin b → F
abbrev Block (b : ℕ) := F × Bits b
abbrev Space (n b : ℕ) := Fin n → Block b
abbrev Table (n b l : ℕ) := Fin n → Fin l → Block b
abbrev Word (n l : ℕ) := Fin n → Fin l
abbrev Signs (n b : ℕ) := Fin n → Bits b → Bool

variable {n b l : ℕ}

def pr {α : Type} [Fintype α] (P : α → Prop) : ℝ :=
  (Fintype.card {x // P x} : ℝ) / Fintype.card α

def step (D : Table n b l) (i : Fin l) : Space n b := fun j => D j i

def offset (D : Table n b l) (w : Word n l) (t : Fin n) : Space n b :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < t.val), step D (w j)

def coeff (w : Word n l) (t : Fin n) : Fin l → F :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < t.val), Pi.single (w j) (1 : F)

def separates (D : Table n b l) (w : Word n l) (i : Fin n) : Prop :=
  ∀ t u, coeff w t ≠ coeff w u → (offset D w t i).2 ≠ (offset D w u i).2

def Good (D : Table n b l) : Prop :=
  ∀ w : Word n l, ∃ s : Finset (Fin n), s.card = n / 2 ∧ ∀ i ∈ s, separates D w i

def sign (u : Bool) (v : F) : ℤ :=
  (if u then 1 else -1) * (if v = 0 then 1 else -1)

def score (f : Signs n b) (x : Space n b) : ℤ :=
  ∑ i, sign (f i (x i).2) (x i).1

def Small {r : ℕ} (d : ℕ) (f : Fin r → Signs n b) (x : Space n b) : Prop :=
  ∀ j, |score (f j) x| ≤ (2 : ℤ) * d

def Safe {r : ℕ} (D : Table n b l) (d : ℕ) (f : Fin r → Signs n b) : Prop :=
  ∀ (x : Space n b) (w : Word n l), Function.Injective (coeff w) →
    ¬ ∀ t, Small d f (x + offset D w t)

def Hits (D : Table n b l) (d : ℕ) : Prop :=
  ∀ L : Space n b →ₗ[F] Bits d, ∀ x, ∃ i, L (step D i) = L x

end
end BlockPartition

namespace BlockPartition
noncomputable section
open scoped Classical

theorem pr_eq {α : Type} [Fintype α] (P : α → Prop) [Fintype {a // P a}] :
    pr P = (Fintype.card {x // P x} : ℝ) / Fintype.card α := by
  unfold pr
  congr 3
  exact Subsingleton.elim _ _

theorem pr_mono {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x → Q x) : pr P ≤ pr Q := by
  unfold pr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have c := Fintype.card_le_of_injective (fun x : {a // P a} => (⟨x.1, h x.1 x.2⟩ : {a // Q a}))
    (fun x y hxy => Subtype.ext (congrArg (fun z : {a // Q a} => z.val) hxy))
  exact_mod_cast c

theorem pr_ex {α ι : Type} [Fintype α] [Fintype ι] (P : ι → α → Prop) :
    pr (fun a => ∃ i, P i a) ≤ ∑ i, pr (P i) := by
  classical
  let f : (Σ i, {a // P i a}) → {a // ∃ i, P i a} := fun z => ⟨z.2.1, z.1, z.2.2⟩
  have hs : Function.Surjective f := by
    rintro ⟨a, i, h⟩
    exact ⟨⟨i,a,h⟩,rfl⟩
  have c := Fintype.card_le_of_surjective f hs
  rw [Fintype.card_sigma] at c
  rw [pr_eq (fun a => ∃ i, P i a)]
  unfold pr
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast c

theorem pr_all {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι] (P : ι → α → Prop) :
    pr (fun a : ι → α => ∀ i, P i (a i)) = ∏ i, pr (P i) := by
  classical
  let e : {a : ι → α // ∀ i, P i (a i)} ≃ (∀ i, {x // P i x}) :=
    ⟨fun a i => ⟨a.1 i, a.2 i⟩, fun g => ⟨fun i => (g i).1, fun i => (g i).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [pr_eq (fun a : ι → α => ∀ i, P i (a i)), Fintype.card_congr e]
  unfold pr
  rw [Fintype.card_pi, Fintype.card_fun, Nat.cast_prod, Nat.cast_pow,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

theorem pr_nn {α : Type} [Fintype α] (P : α → Prop) : 0 ≤ pr P := by
  unfold pr
  positivity

theorem pr_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    pr (fun a => P (e a)) = pr P := by
  classical
  let f : {a // P (e a)} ≃ {b // P b} :=
    ⟨fun a => ⟨e a, a.2⟩, fun b => ⟨e.symm b, by simp [b.2]⟩,
      fun _ => Subtype.ext (e.symm_apply_apply _), fun _ => Subtype.ext (e.apply_symm_apply _)⟩
  unfold pr
  rw [Fintype.card_congr f, Fintype.card_congr e]

end
end BlockPartition

namespace BlockPartition
noncomputable section
open scoped Classical

theorem dim_space {n b : ℕ} : Module.finrank F (Space n b) = n * (b + 1) := by
  simp [Space, Block, Bits, Module.finrank_pi_fintype, Module.finrank_prod, Nat.add_comm]

theorem gr_dim_le {n b : ℕ} : n ≤ Module.finrank F (Space n b) := by
  rw [dim_space]
  exact Nat.le_mul_of_pos_right n (by omega)

theorem gr_coset {n b d : ℕ} (N : ℕ) (e : Space n b ≃ₗ[F] (Fin N → F))
    (S : AffineSubspace F (Fin N → F)) (hn : d < N)
    (hs : N ≤ Module.finrank F S.direction + d) :
    ∃ (L : Space n b →ₗ[F] Bits d) (x : Space n b), ∀ y, L y = L x → e y ∈ S := by
  have hne : S ≠ ⊥ := by
    intro h
    rw [h, AffineSubspace.direction_bot] at hs
    simp at hs
    omega
  obtain ⟨p, hp⟩ := S.nonempty_iff_ne_bot.mpr hne
  let Q := S.direction.mkQ
  have hdim : Module.finrank F ((Fin N → F) ⧸ S.direction) ≤ Module.finrank F (Bits d) := by
    have hh := S.direction.finrank_quotient_add_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at hh
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hdim
  refine ⟨f.comp (Q.comp e.toLinearMap), e.symm p, ?_⟩
  intro y hy
  change f (Q (e y)) = f (Q (e (e.symm p))) at hy
  rw [e.apply_symm_apply] at hy
  apply (AffineSubspace.vsub_right_mem_direction_iff_mem hp (e y)).mp
  change e y - p ∈ S.direction
  have hz : e y - p ∈ LinearMap.ker Q := by
    rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (hf hy)
  simpa [Q] using hz

theorem gr_sparse {n b d : ℕ} (L : Space n b →ₗ[F] Bits d) (x : Space n b) :
    ∃ (z : Space n b) (s : Finset (Fin n)), L z = L x ∧ s.card ≤ d ∧ ∀ i ∉ s, z i = 0 := by
  let v : Fin n → Space n b := fun i => Pi.single i (x i)
  have hx : ∑ i, v i = x := by
    ext i : 1
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [v]
    · intro j _ hj
      exact Pi.single_eq_of_ne (Ne.symm hj) _
    · simp
  obtain ⟨κ,a,ha,hspan,hli⟩ := exists_linearIndependent' F (L ∘ v)
  let := Fintype.ofInjective a ha
  have hm : L x ∈ Submodule.span F (Set.range ((L ∘ v) ∘ a)) := by
    rw [hspan, ← hx, map_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hm
  refine ⟨∑ i, c i • v (a i), Finset.univ.image a, ?_, ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact hc
  · have hc' := hli.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at hc'
    simpa using Finset.card_image_le.trans (show (Finset.univ : Finset κ).card ≤ d by simpa)
  · intro i hi
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hij : i ≠ a j := fun h => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩)
    simp [v, Pi.single_eq_of_ne hij]

end
end BlockPartition

namespace BlockPartition
noncomputable section
open scoped Classical

/-- Translating a fiber by representatives of the image gives disjoint copies. -/
theorem pr_path_fiber {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (L : A →+ B) (hL : Function.Surjective L) (y : B) :
    pr (fun x => L x = y) ≤ 1 / (Fintype.card B : ℝ) := by
  classical
  let g := Function.surjInv hL
  have hg : ∀ b, L (g b) = b := Function.surjInv_eq hL
  let f : {x // L x = y} × B → A := fun z => z.1.1 + g z.2
  have hf : Function.Injective f := by
    rintro ⟨⟨x, hx⟩, a⟩ ⟨⟨x', hx'⟩, a'⟩ e
    change x + g a = x' + g a' at e
    have e' := congrArg L e
    rw [map_add, map_add, hg, hg, hx, hx'] at e'
    have ea := add_left_cancel e'
    subst a'
    have ex := add_right_cancel e
    subst x'
    rfl
  have c := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod] at c
  unfold pr
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast c

variable {n b l : ℕ}

/-- The second coordinates of a single row evaluated against a coefficient vector. -/
def pathEval (v : Fin l → F) : (Fin l → Block b) →+ Bits b where
  toFun R := ∑ i, v i • (R i).2
  map_zero' := by simp
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]

theorem pathEval_point (v : Fin l → F) (R : Fin l → Block b) :
    pathEval v R = ∑ i, v i • (R i).2 := rfl

/-- For a nonzero coefficient vector, one row entry suffices to realize any value. -/
theorem pathEval_onto (v : Fin l → F) (hv : v ≠ 0) :
    Function.Surjective (pathEval (b := b) v) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  intro y
  refine ⟨Pi.single i (0, (v i)⁻¹ • y), ?_⟩
  rw [pathEval_point, Finset.sum_eq_single i]
  · simp [smul_smul, mul_inv_cancel₀ hi]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

theorem pathEval_sub (v v' : Fin l → F) (R : Fin l → Block b) :
    pathEval (v - v') R = pathEval v R - pathEval v' R := by
  simp [pathEval_point, sub_smul, Finset.sum_sub_distrib]

theorem pathEval_offset (D : Table n b l) (w : Word n l) (i t : Fin n) :
    pathEval (coeff w t) (D i) = (offset D w t i).2 := by
  rw [pathEval_point]
  simp only [coeff, Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [offset, step, Finset.sum_apply, Prod.snd_sum, Pi.single_apply, ite_smul]

def pathCollision (w : Word n l) (p : Fin n × Fin n) (R : Fin l → Block b) : Prop :=
  coeff w p.1 ≠ coeff w p.2 ∧ pathEval (coeff w p.1) R = pathEval (coeff w p.2) R

theorem pathCollision_pr (w : Word n l) (p : Fin n × Fin n) :
    pr (pathCollision (b := b) w p) ≤ 1 / (2 : ℝ)^b := by
  by_cases h : coeff w p.1 ≠ coeff w p.2
  · have hL := pathEval_onto (b := b) _ (sub_ne_zero.mpr h)
    refine (pr_mono ?_).trans ((pr_path_fiber _ hL 0).trans ?_)
    · intro x hx
      rw [pathEval_sub, hx.2, sub_self]
    · simp [Bits, F, ZMod.card]
  · simp [pathCollision, h, pr]

theorem pathAny_pr (w : Word n l) :
    pr (fun R : Fin l → Block b => ∃ p, pathCollision w p R) ≤
      (n : ℝ)^2 / (2 : ℝ)^b := by
  refine (pr_ex (pathCollision (b := b) w)).trans ?_
  calc
    _ ≤ ∑ _p : Fin n × Fin n, 1 / (2 : ℝ)^b :=
      Finset.sum_le_sum (fun p _ => pathCollision_pr w p)
    _ = _ := by simp [Fintype.card_prod, sq, div_eq_mul_inv]

theorem pr_path_le_one {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    pr P ≤ 1 := by
  classical
  unfold pr
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Fintype.card_subtype_le P

def pathEvent (w : Word n l) (s : Finset (Fin n)) (i : Fin n) (R : Fin l → Block b) : Prop :=
  i ∈ s → ∃ p, pathCollision w p R

theorem pathEvent_pr (w : Word n l) (s : Finset (Fin n)) :
    pr (fun D : Table n b l => ∀ i, pathEvent w s i (D i)) ≤
      ((n : ℝ)^2 / (2 : ℝ)^b)^s.card := by
  classical
  refine (pr_all (pathEvent (b := b) w s)).le.trans ?_
  refine le_trans (b := ∏ i, if i ∈ s then (n : ℝ)^2 / (2 : ℝ)^b else 1) ?_ ?_
  · apply Finset.prod_le_prod (fun i _ => pr_nn _)
    intro i _
    split_ifs with h
    · exact (pr_mono (fun R hR => hR h)).trans (pathAny_pr w)
    · exact pr_path_le_one _
  · have hf : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
    rw [← Finset.prod_filter, hf, Finset.prod_const]

/-- A failure of separation has a witness of exactly half the blocks. -/
theorem pathWitness {D : Table n b l} (_hn : 4 ∣ n) (hD : ¬ Good D) :
    ∃ z : Word n l × {s : Finset (Fin n) // s.card = n / 2},
      ∀ i, pathEvent z.1 z.2.1 i (D i) := by
  classical
  unfold Good at hD
  push Not at hD
  obtain ⟨w, hw⟩ := hD
  let T := Finset.univ.filter (separates D w)
  have ht : T.card < n / 2 := by
    by_contra! h
    obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq h
    obtain ⟨i, hi, hbad⟩ := hw s hc
    exact hbad (Finset.mem_filter.mp (hs hi)).2
  have hu : n / 2 ≤ Tᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq hu
  refine ⟨(w, ⟨s, hc⟩), ?_⟩
  intro i hi
  have hbad : ¬ separates D w i := fun hi' =>
    Finset.mem_compl.mp (hs hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
  unfold separates at hbad
  push Not at hbad
  obtain ⟨t, u, htu, e⟩ := hbad
  exact ⟨(t,u), htu, by rw [pathEval_offset, pathEval_offset]; exact e⟩

/-- Union over words and subsets of blocks, using independence between rows. -/
theorem path_bound {n b l : ℕ} (hn : 4 ∣ n) (_hn4 : 4 ≤ n) :
    pr (fun D : Table n b l => ¬ Good D) ≤
      (l : ℝ)^n * 2^n * (((n:ℝ)^2) / (2:ℝ)^b)^(n/2) := by
  classical
  let S := {s : Finset (Fin n) // s.card = n / 2}
  let P : Word n l × S → Table n b l → Prop := fun z D => ∀ i, pathEvent z.1 z.2.1 i (D i)
  refine (pr_mono (fun D hD => pathWitness hn hD)).trans ((pr_ex P).trans ?_)
  calc
    _ ≤ ∑ _z : Word n l × S, (((n:ℝ)^2) / (2:ℝ)^b)^(n/2) := by
      apply Finset.sum_le_sum
      intro z _
      simpa only [z.2.2] using pathEvent_pr (b := b) z.1 z.2.1
    _ = (l : ℝ)^n * (Fintype.card S : ℝ) * (((n:ℝ)^2) / (2:ℝ)^b)^(n/2) := by
      simp [Word, Fintype.card_prod]
    _ ≤ _ := by
      have hs : Fintype.card S ≤ 2 ^ n := by
        simpa only [Fintype.card_finset, Fintype.card_fin] using
          Fintype.card_subtype_le (fun s : Finset (Fin n) => s.card = n / 2)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hs

end
end BlockPartition

namespace BlockPartition
noncomputable section
open scoped BigOperators Classical
open Finset

private theorem scCbSq (j : ℕ) :
    (j + 1) * (Nat.centralBinom j)^2 ≤ 16^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    suffices h : (j + 1)^2 * ((j + 1 + 1) * Nat.centralBinom (j+1)^2) ≤
        (j + 1)^2 * 16^(j+1) from Nat.le_of_mul_le_mul_left h (by positivity)
    have h : (j + 2) * (2 * j + 1)^2 ≤ 4*(j+1)^3 := by nlinarith [sq_nonneg j]
    calc
      _ = (j + 2) * ((j+1) * Nat.centralBinom (j+1))^2 := by ring
      _ = ((j + 2) * (2*j+1)^2) * (4 * (Nat.centralBinom j)^2) := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ 4*(j+1)^3 * (4 * (Nat.centralBinom j)^2) := Nat.mul_le_mul_right _ h
      _ = ((j+1)^2 * 16) * ((j+1) * (Nat.centralBinom j)^2) := by ring
      _ ≤ ((j+1)^2 * 16) * 16^j := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

private theorem scCb (m : ℕ) :
    m * Nat.centralBinom (m^2) ≤ 2^(2*(m^2)) := by
  have h : (m * Nat.centralBinom (m^2))^2 ≤ (2^(2*(m^2)))^2 := by
    calc
      _ = m^2 * Nat.centralBinom (m^2)^2 := mul_pow _ _ _
      _ ≤ (m^2+1) * Nat.centralBinom (m^2)^2 :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ 16^(m^2) := scCbSq _
      _ = _ := by
        rw [← pow_mul, show 2*m^2*2 = 4*m^2 by ring, pow_mul]
        norm_num
  exact le_of_not_gt (fun hlt => h.not_gt (Nat.pow_lt_pow_left hlt (by decide)))

variable {n b m : ℕ} {s : Finset (Fin n)}

private def scIndex (hs : s.card = 2 * (m^2)) (k : ℕ) :
    ↥(s.powersetCard k) ↪ Fin (Nat.centralBinom (m^2)) := by
  have h : Fintype.card ↥(s.powersetCard k) ≤ Nat.centralBinom (m^2) := by
    rw [Fintype.card_coe, Finset.card_powersetCard, hs]
    exact Nat.choose_le_centralBinom _ _
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb h)

private def scCode (hs : s.card = 2 * (m^2)) (p : Finset (Fin n))
    (hp : p ⊆ s) : Fin (Nat.centralBinom (m^2)) :=
  scIndex hs p.card ⟨p, mem_powersetCard.mpr ⟨hp, rfl⟩⟩

private theorem scDecode (hs : s.card = 2 * (m^2)) (p q : Finset (Fin n))
    (hp : p ⊆ s) (hq : q ⊆ s) (hc : p.card = q.card)
    (he : scCode hs p hp = scCode hs q hq) : p = q := by
  let z : ↥(s.powersetCard p.card) := ⟨q, mem_powersetCard.mpr ⟨hq, hc.symm⟩⟩
  have hq' : scCode hs q hq = scIndex hs p.card z := by
    suffices hh : ∀ k (h : q.card = k), scCode hs q hq =
        scIndex hs k ⟨q, mem_powersetCard.mpr ⟨hq, h⟩⟩ from hh _ hc.symm
    rintro k rfl
    rfl
  rw [hq'] at he
  exact congrArg Subtype.val ((scIndex hs p.card).injective he)

private def scPos (s : Finset (Fin n)) (f : Signs n b) (x : Space n b) :=
  s.filter fun i => sign (f i (x i).2) (x i).1 = 1

private theorem scSum (s : Finset (Fin n)) (f : Signs n b) (x : Space n b) :
    ∑ i ∈ s, sign (f i (x i).2) (x i).1 =
      2 * ((scPos s f x).card : ℤ) - s.card := by
  calc
    _ = ∑ i ∈ s, ((if sign (f i (x i).2) (x i).1 = 1 then (2 : ℤ) else 0) - 1) := by
      apply sum_congr rfl
      intro i _
      unfold sign
      by_cases hu : f i (x i).2 = true <;> by_cases hv : (x i).1 = 0 <;> norm_num [hu, hv]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const]
      simp [scPos, mul_comm]

private def scPatch (x : Fin n → Space n b) (s : Finset (Fin n)) (f : Signs n b)
    (g : Fin n × ↥s → Bool) : Signs n b := by
  classical
  exact fun i z => if h : ∃ p : Fin n × ↥s, p.2.val = i ∧ (x p.1 i).2 = z
                    then g h.choose else f i z

private theorem scPatchAt (x : Fin n → Space n b) (f : Signs n b)
    (g : Fin n × ↥s → Bool)
    (hinj : ∀ i ∈ s, Function.Injective (fun t => (x t i).2)) (p : Fin n × ↥s) :
    scPatch x s f g p.2.val (x p.1 p.2.val).2 = g p := by
  classical
  have h : ∃ q : Fin n × ↥s, q.2.val = p.2.val ∧ (x q.1 p.2.val).2 = (x p.1 p.2.val).2 :=
    ⟨p,rfl,rfl⟩
  have he : h.choose = p :=
    Prod.ext (hinj p.2.val p.2.property h.choose_spec.2) (Subtype.ext h.choose_spec.1)
  simp only [scPatch, dif_pos h, he]

private theorem scOutside (x : Fin n → Space n b) {f g : Signs n b}
    {a c : Fin n × ↥s → Bool} (he : scPatch x s f a = scPatch x s g c)
    {i : Fin n} {z : Bits b}
    (h : ¬∃ p : Fin n × ↥s, p.2.val = i ∧ (x p.1 i).2 = z) : f i z = g i z := by
  simpa only [scPatch, dif_neg h] using congrFun (congrFun he i) z

private theorem scSameSize (x : Fin n → Space n b) {f g : Signs n b}
    {a c : Fin n × ↥s → Bool} (he : scPatch x s f a = scPatch x s g c)
    (t : Fin n) (ht : score f (x t) = score g (x t)) :
    (scPos s f (x t)).card = (scPos s g (x t)).card := by
  have hd : ∑ i ∈ s, (sign (f i (x t i).2) (x t i).1 - sign (g i (x t i).2) (x t i).1) =
      ∑ i, (sign (f i (x t i).2) (x t i).1 - sign (g i (x t i).2) (x t i).1) := by
    apply sum_subset (subset_univ s)
    intro i _ hi
    rw [scOutside x he, sub_self]
    rintro ⟨p,hp,_⟩
    exact hi (hp ▸ p.2.property)
  rw [sum_sub_distrib, sum_sub_distrib, scSum, scSum] at hd
  unfold score at ht
  omega

private theorem scRecover (x : Fin n → Space n b) (hs : s.card = 2 * (m^2))
    {f g : Signs n b} {a c : Fin n × ↥s → Bool} (he : scPatch x s f a = scPatch x s g c)
    (ht : ∀ t, score f (x t) = score g (x t))
    (hr : ∀ t, scCode hs (scPos s f (x t)) (filter_subset ..) =
             scCode hs (scPos s g (x t)) (filter_subset ..)) : f = g := by
  classical
  funext i z
  by_cases h : ∃ p : Fin n × ↥s, p.2.val = i ∧ (x p.1 i).2 = z
  · obtain ⟨⟨t,u⟩,hu,hz⟩ := h
    change u.val = i at hu
    change (x t i).2 = z at hz
    subst i z
    have hk := scDecode hs _ _ _ _ (scSameSize x he t (ht t)) (hr t)
    have hv : u.val ∈ scPos s f (x t) ↔ u.val ∈ scPos s g (x t) := by rw [hk]
    simp only [scPos, mem_filter, u.property, true_and] at hv
    by_cases hw : (x t u.val).1 = 0 <;>
      cases hf : f u.val (x t u.val).2 <;> cases hg : g u.val (x t u.val).2 <;>
      first | rfl | norm_num [sign, hw, hf, hg] at hv
  · exact scOutside x he h

private def scScoreCode (d : ℕ) (a : ℤ) (ha : |a| ≤ 2 * d) : Fin (4*d+1) :=
  ⟨(a + 2 * d).toNat, by rw [abs_le] at ha; omega⟩

private theorem scCard (d : ℕ) (x : Fin n → Space n b) (s : Finset (Fin n))
    (hs : s.card = 2 * (m^2))
    (hinj : ∀ i ∈ s, Function.Injective (fun t => (x t i).2)) :
    Fintype.card {f : Signs n b // ∀ t, |score f (x t)| ≤ (2 : ℤ) * d} * 2^(n * s.card) ≤
      Fintype.card (Signs n b) * ((4*d+1)*Nat.centralBinom (m^2))^n := by
  classical
  let P := {f : Signs n b // ∀ t, |score f (x t)| ≤ (2 : ℤ) * d}
  let pack : P × (Fin n × ↥s → Bool) →
      Signs n b × (Fin n → Fin (4*d+1) × Fin (Nat.centralBinom (m^2))) :=
    fun z => ⟨scPatch x s z.1.val z.2, fun t =>
      ⟨scScoreCode d _ (z.1.property t), scCode hs (scPos s z.1.val (x t)) (filter_subset ..)⟩⟩
  have hinjP : Function.Injective pack := by
    rintro ⟨⟨f,hf⟩,a⟩ ⟨⟨g,hg⟩,c⟩ he
    have hw : scPatch x s f a = scPatch x s g c := congrArg Prod.fst he
    apply Prod.ext
    · apply Subtype.ext
      apply scRecover x hs hw
      · intro t
        have ht : (score f (x t)+2*d).toNat = (score g (x t)+2*d).toNat :=
          congrArg (fun z => (z.2 t).1.val) he
        have ff := abs_le.mp (hf t)
        have gg := abs_le.mp (hg t)
        omega
      · intro t
        exact congrArg (fun z => (z.2 t).2) he
    · change a = c
      funext p
      rw [← scPatchAt x f a hinj p, hw, scPatchAt x g c hinj p]
  simpa only [P, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_bool] using Fintype.card_le_of_injective pack hinjP

theorem score_bound {n b m : ℕ} (d : ℕ) (x : Fin n → Space n b) (s : Finset (Fin n))
    (hs : s.card = 2 * (m^2)) (hm : 1 ≤ m)
    (hinj : ∀ i ∈ s, Function.Injective (fun t => (x t i).2)) :
    pr (fun f : Signs n b => ∀ t, |score f (x t)| ≤ (2 : ℤ) * d) ≤
      (((4 : ℝ) * d + 1) / m) ^ n := by
  classical
  let P := {f : Signs n b // ∀ t, |score f (x t)| ≤ (2 : ℤ) * d}
  have hn := scCard d x s hs hinj
  have hx : Fintype.card P * m^n ≤ Fintype.card (Signs n b) * (4*d+1)^n := by
    have hp : 0 < (2:ℕ)^(n*s.card) := by positivity
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = (Fintype.card P * 2^(n*s.card)) * m^n := by ring
      _ ≤ (Fintype.card (Signs n b) * ((4*d+1)*Nat.centralBinom (m^2))^n) * m^n :=
        Nat.mul_le_mul_right _ hn
      _ = Fintype.card (Signs n b) * (4*d+1)^n * (m * Nat.centralBinom (m^2))^n := by
        rw [mul_pow (4*d+1), mul_pow m]; ring
      _ ≤ Fintype.card (Signs n b) * (4*d+1)^n * (2^s.card)^n := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        rw [hs]; exact scCb m
      _ = _ := by rw [← pow_mul, mul_comm s.card n]
  unfold pr
  rw [div_pow]
  have hp : (0:ℝ) < Fintype.card (Signs n b) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hp (by positivity), mul_comm ((4*(d:ℝ)+1)^n)]
  exact_mod_cast hx

end
end BlockPartition

namespace BlockPartition
noncomputable section
open scoped BigOperators Classical

private theorem scCount {n b l : ℕ} :
    Fintype.card {z : Space n b × Word n l // Function.Injective (coeff z.2)} ≤
      (2^(b+1)*l)^n := by
  apply le_trans (Fintype.card_subtype_le _)
  simp [Space, Word, Block, Bits, F, Fintype.card_prod, ZMod.card,
    mul_pow, pow_succ, mul_comm]

theorem safe_bound {n b l d r m : ℕ} (D : Table n b l) (hg : Good D)
    (hn : n = 4 * m^2) (hm : 1 ≤ m) :
    pr (fun f : Fin r → Signs n b => ¬ Safe D d f) ≤
      ((2 : ℝ)^(b+1) * l * (((4 : ℝ)*d+1)/m)^r)^n := by
  let Z := {z : Space n b × Word n l // Function.Injective (coeff z.2)}
  let p (z : Z) (t : Fin n) : Space n b := z.val.1 + offset D z.val.2 t
  let A (z : Z) (f : Signs n b) := ∀ t, |score f (p z t)| ≤ (2 : ℤ) * d
  let E (z : Z) (f : Fin r → Signs n b) := ∀ j, A z (f j)
  let q : ℝ := ((4 : ℝ)*d+1)/m
  have hz (z : Z) : pr (E z) ≤ (q^n)^r := by
    obtain ⟨s, hs, hsep⟩ := hg z.val.2
    have hc : s.card = 2 * (m^2) := by omega
    have hi : ∀ i ∈ s, Function.Injective (fun t => (p z t i).2) := by
      intro i hsi t u he
      apply z.property
      by_contra hne
      apply hsep i hsi t u hne
      exact add_left_cancel (show (z.val.1 i).2 + (offset D z.val.2 t i).2 =
                              (z.val.1 i).2 + (offset D z.val.2 u i).2 from he)
    unfold E
    rw [pr_all (fun _ : Fin r => A z)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (pr_nn _) (score_bound d (p z) s hc hm hi) r
  have hc : (Fintype.card Z : ℝ) ≤ ((2 : ℝ)^(b+1) * l)^n := by
    exact_mod_cast (scCount (n := n) (b := b) (l := l))
  calc
    _ ≤ pr (fun f => ∃ z, E z f) := by
      apply pr_mono
      intro f hf
      unfold Safe at hf
      obtain ⟨x,hx⟩ := not_forall.mp hf
      obtain ⟨w,hw⟩ := not_forall.mp hx
      obtain ⟨hinj,hs⟩ := Classical.not_imp.mp hw
      exact ⟨⟨(x,w), hinj⟩, fun j t => (not_not.mp hs) t j⟩
    _ ≤ ∑ z, pr (E z) := pr_ex E
    _ ≤ ∑ _z : Z, (q^n)^r := Finset.sum_le_sum (fun z _ => hz z)
    _ = (Fintype.card Z : ℝ) * (q^n)^r := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((2 : ℝ)^(b+1) * l)^n * (q^n)^r := by
      apply mul_le_mul_of_nonneg_right hc
      unfold q
      positivity
    _ = _ := by
      rw [← pow_mul, mul_comm n r, pow_mul q, ← mul_pow]

end
end BlockPartition

namespace BlockPartition
noncomputable section
open scoped BigOperators Classical

variable {n b l d : ℕ}

private theorem scMiss (L : Space n b →ₗ[F] Bits d) (x : Space n b) :
    pr (fun a => L a ≠ L x) ≤ 1 - 1 / (2:ℝ)^d := by
  let g (y : Bits d) := if h : ∃ z, L z = y then h.choose else 0
  have hg (a : Space n b) : L (g (L a)) = L a := by
    have h : ∃ z, L z = L a := ⟨a,rfl⟩
    simpa only [g, dif_pos h] using h.choose_spec
  let f : Space n b → Bits d × {z // L z = L x} :=
    fun a => ⟨L a, a - g (L a) + x, by rw [map_add, map_sub, hg, sub_self, zero_add]⟩
  have hf : Function.Injective f := by
    intro a a' h
    have hl : L a = L a' := congrArg Prod.fst h
    have hh : a - g (L a) + x = a' - g (L a') + x := congrArg (fun z => z.2.val) h
    rw [hl] at hh
    exact sub_left_inj.mp (add_right_cancel hh)
  have c := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, show Fintype.card (Bits d) = 2^d by simp [Bits, F, ZMod.card]] at c
  have h : 1 / (2:ℝ)^d * Fintype.card (Space n b) ≤ Fintype.card {z // L z = L x} := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast c
  rw [pr_eq (fun a => L a ≠ L x), div_le_iff₀ (by positivity)]
  change (Fintype.card {z // ¬ L z = L x} : ℝ) ≤ _
  rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le _),
    sub_mul, one_mul]
  exact sub_le_sub_left h _

private theorem scMissTable (L : Space n b →ₗ[F] Bits d) (x : Space n b) :
    pr (fun D : Table n b l => ∀ i, L (step D i) ≠ L x) ≤ (1 - 1 / (2:ℝ)^d)^l := by
  let e : Table n b l ≃ (Fin l → Space n b) :=
    ⟨step, fun a j i => a i j, fun _ => rfl, fun _ => rfl⟩
  calc
    _ = pr (fun a : Fin l → Space n b => ∀ i, L (a i) ≠ L x) :=
      pr_equiv e (fun a => ∀ i, L (a i) ≠ L x)
    _ = (pr (fun a => L a ≠ L x))^l := by
      rw [pr_all (fun _ : Fin l => fun a => L a ≠ L x),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := pow_le_pow_left₀ (pr_nn _) (scMiss L x) _

private theorem scCoverCard :
    Fintype.card ((Fin (n*(b+1)) → Bits d) × Space n b) = 2^(n*(b+1)*(d+1)) := by
  simp only [Space, Block, Bits, F, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]
  rw [mul_comm 2 (2^b), ← pow_succ, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

theorem hit_bound {n b l d : ℕ} :
    pr (fun D : Table n b l => ¬ Hits D d) ≤
      (2:ℝ)^(n*(b+1)*(d+1)) * (1 - 1 / (2:ℝ)^d)^l := by
  let Z := (Fin (n*(b+1)) → Bits d) × Space n b
  let B := Module.finBasisOfFinrankEq F (Space n b) dim_space
  let mk : (Fin (n*(b+1)) → Bits d) ≃ₗ[F] (Space n b →ₗ[F] Bits d) := B.constr F
  let E (z : Z) (D : Table n b l) := ∀ i, mk z.1 (step D i) ≠ mk z.1 z.2
  have hz : (Fintype.card Z : ℝ) = 2^(n*(b+1)*(d+1)) := by
    exact_mod_cast scCoverCard (n := n) (b := b) (d := d)
  calc
    _ ≤ pr (fun D => ∃ z, E z D) := by
      apply pr_mono
      intro D h
      unfold Hits at h
      obtain ⟨L,hL⟩ := not_forall.mp h
      obtain ⟨x,hx⟩ := not_forall.mp hL
      refine ⟨⟨mk.symm L, x⟩, ?_⟩
      change ∀ i, (mk (mk.symm L)) (step D i) ≠ (mk (mk.symm L)) x
      rw [mk.apply_symm_apply]
      exact not_exists.mp hx
    _ ≤ ∑ z, pr (E z) := pr_ex E
    _ ≤ ∑ _z : Z, (1 - 1 / (2:ℝ)^d)^l :=
      Finset.sum_le_sum (fun z _ => scMissTable (mk z.1) z.2)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hz]

end
end BlockPartition

namespace BlockPartition
open scoped BigOperators Pointwise
open SimpleGraph Module
noncomputable section
variable {n b l d r : ℕ}

private lemma gr_twice (x : Space n b) : x + x = 0 := by
  calc
    x + x = ((1 : F) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [show (1 : F) + 1 = 0 by decide, zero_smul]

private lemma gr_coeff_sum (w : Word n l) (t : Fin n) :
    ∑ i, coeff w t i = (t.val : F) := by
  have eq : (Finset.univ.filter (fun j : Fin n => j.val < t.val)) = Finset.Iio t := by
    ext j
    simp
  unfold coeff
  simp_rw [Finset.sum_apply]
  rw [Finset.sum_comm, eq]
  simp [Pi.single_apply, Fin.card_Iio]

private lemma gr_offset_linear (D : Table n b l) (w : Word n l) (t : Fin n) :
    ∑ i, coeff w t i • step D i = offset D w t := by
  unfold coeff offset
  simp_rw [Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (w j)]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private lemma gr_closed_mod {D : Table n b l} (hg : Good D) (hn : 4 ≤ n)
    (w : Word n l) (t u : Fin n) (h : offset D w t = offset D w u) :
    t.val % 2 = u.val % 2 := by
  obtain ⟨s, cs, hs⟩ := hg w
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hco : coeff w t = coeff w u := by
    by_contra he
    exact hs i hi t u he (by rw [h])
  have hh : (t.val : F) = (u.val : F) := by
    rw [← gr_coeff_sum w, ← gr_coeff_sum w, hco]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hh

private lemma gr_off_succ (D : Table n b l) (w : Word n l) {i : ℕ} (hi : i+1 < n) :
    offset D w ⟨i+1, hi⟩ = offset D w ⟨i, by omega⟩ + step D (w ⟨i, by omega⟩) := by
  have eq : (Finset.univ.filter (fun j : Fin n => j.val < i+1)) =
      insert ⟨i, by omega⟩ (Finset.univ.filter (fun j : Fin n => j.val < i)) := by
    ext j
    simp [Fin.ext_iff]
    omega
  unfold offset
  rw [eq, Finset.sum_insert (by simp), add_comm]

private def gr_graph (D : Table n b l) (d : ℕ) (f : Fin r → Signs n b)
    (hg : Good D) (hn : 4 ≤ n) : SimpleGraph {x // Small d f x} where
  Adj x y := ∃ i, y.val = x.val + step D i
  symm := by
    constructor
    rintro x y ⟨i, h⟩
    exact ⟨i, by rw [h, add_assoc, gr_twice, add_zero]⟩
  loopless := by
    constructor
    rintro x ⟨i, h⟩
    have hz : step D i = 0 := add_left_cancel (show x.val + step D i = x.val + 0 by
      rw [← h, add_zero])
    let w : Word n l := fun _ => i
    have he : offset D w ⟨0, by omega⟩ = offset D w ⟨1, by omega⟩ := by
      rw [gr_off_succ D w (i := 0) (by omega), show w ⟨0, by omega⟩ = i from rfl, hz, add_zero]
    have hp := gr_closed_mod hg hn w _ _ he
    exact (show (0 : ℕ) % 2 ≠ 1 % 2 by decide) hp

private lemma gr_walk_word {D : Table n b l} {f : Fin r → Signs n b}
    {hg : Good D} {hn : 4 ≤ n} {x y : {x // Small d f x}}
    (p : (gr_graph D d f hg hn).Walk x y) (i₀ : Fin l) :
    ∃ w : Word n l, ∀ t : Fin n, t.val ≤ p.length →
      (p.getVert t.val).val = x.val + offset D w t := by
  have hw : ∀ i : Fin n, ∃ j : Fin l, i.val < p.length →
      (p.getVert (i.val+1)).val = (p.getVert i.val).val + step D j := by
    intro i
    by_cases h : i.val < p.length
    · obtain ⟨j, hj⟩ := p.adj_getVert_succ h
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i₀, fun h' => (h h').elim⟩
  choose w hw using hw
  refine ⟨w, ?_⟩
  rintro ⟨i, hi⟩ hit
  change i ≤ p.length at hit
  change (p.getVert i).val = _
  induction i with
  | zero => simp [offset]
  | succ i ih =>
    rw [gr_off_succ, ← add_assoc, ← ih (by omega) (by omega)]
    exact hw ⟨i, by omega⟩ hit

/-- A short return is even by separation. On a longer walk, safety forces a repeated
formal prefix in the first `n` vertices. Remove that even segment and use induction. -/
private lemma gr_walk_even {D : Table n b l} {f : Fin r → Signs n b}
    {hg : Good D} {hn : 4 ≤ n} {x : {x // Small d f x}}
    (p : (gr_graph D d f hg hn).Walk x x) (i₀ : Fin l) (hs : Safe D d f) :
    p.length % 2 = 0 := by
  induction p using WellFounded.induction
      (InvImage.wf (fun q : (gr_graph D d f hg hn).Walk x x => q.length) Nat.lt_wfRel.wf) with
  | h p ih =>
    obtain ⟨w, hw⟩ := gr_walk_word p i₀
    by_cases hlen : p.length < n
    · have he : offset D w ⟨p.length, hlen⟩ = offset D w ⟨0, by omega⟩ := by
        apply add_left_cancel (a := x.val)
        rw [← hw _ le_rfl, ← hw _ (Nat.zero_le _)]
        simp
      exact gr_closed_mod hg hn w _ _ he
    have hni : ¬ Function.Injective (coeff w) := by
      intro hinj
      apply hs x.val w hinj
      intro t
      rw [← hw t (by omega)]
      exact (p.getVert t.val).property
    have hdup : ∃ i j : Fin n, i.val < j.val ∧ coeff w i = coeff w j := by
      by_contra h
      apply hni
      intro i j he
      rcases lt_trichotomy i.val j.val with hlt|heq|hgt
      · exact (h ⟨i, j, hlt, he⟩).elim
      · exact Fin.ext heq
      · exact (h ⟨j, i, hgt, he.symm⟩).elim
    obtain ⟨i, j, hij, hc⟩ := hdup
    have he : offset D w i = offset D w j := by
      rw [← gr_offset_linear, ← gr_offset_linear D w j, hc]
    have hmod := gr_closed_mod hg hn w i j he
    have hv : p.getVert i.val = p.getVert j.val := by
      apply Subtype.ext
      rw [hw i (by omega), hw j (by omega), he]
    let q := ((p.take i.val).copy rfl hv).append (p.drop j.val)
    have hq : q.length = i.val + (p.length - j.val) := by
      simp only [q, Walk.length_append, Walk.length_copy, Walk.take_length,
        Walk.drop_length, inf_eq_left.mpr (show i.val ≤ p.length by omega)]
    have hq' := ih q (show q.length < p.length by omega)
    omega

private lemma gr_two_color {V : Type} (G : SimpleGraph V)
    (h : ∀ x : V, ∀ p : G.Walk x x, p.length % 2 = 0) :
    ∃ c : V → Fin 2, ∀ x y, G.Adj x y → c x ≠ c y := by
  have hex : ∀ C : G.ConnectedComponent, ∃ x, G.connectedComponentMk x = C := by
    intro C
    induction C using ConnectedComponent.ind with
    | h x => exact ⟨x, rfl⟩
  choose root hroot using hex
  have hpath (x : V) : G.Reachable x (root (G.connectedComponentMk x)) :=
    ConnectedComponent.exact (hroot _).symm
  let p (x : V) : G.Walk x (root (G.connectedComponentMk x)) := Classical.choice (hpath x)
  refine ⟨fun x => ⟨(p x).length % 2, by omega⟩, ?_⟩
  intro x y hxy he
  have hv : (p x).length % 2 = (p y).length % 2 := congrArg Fin.val he
  have hr := congrArg root (ConnectedComponent.connectedComponentMk_eq_of_adj hxy)
  have hh := h x (((p x).copy rfl hr).append ((Walk.cons hxy (p y)).reverse))
  rw [Walk.length_append, Walk.length_copy, Walk.length_reverse, Walk.length_cons] at hh
  omega

private def gr_flip (n b : ℕ) : Space n b := fun _ => (1, 0)

/-- Flipping the first bit of every block cancels the two scores except on the
blocks where we correct the flip to reach the prescribed coset. -/
private lemma gr_flip_score (f : Signs n b) (x y z : Space n b) (s : Finset (Fin n))
    (hz : ∀ i ∉ s, z i = 0) (he : x + y = gr_flip n b + z) :
    |score f x + score f y| ≤ 2 * (s.card : ℤ) := by
  let g (i : Fin n) : ℤ :=
    sign (f i (x i).2) (x i).1 + sign (f i (y i).2) (y i).1
  have hx : x = gr_flip n b + z + y := by rw [← he, add_assoc, gr_twice, add_zero]
  have hzero : ∀ i ∉ s, g i = 0 := by
    intro i hi
    have hxi : x i = ((1, 0) : Block b) + y i := by
      rw [hx, Pi.add_apply, Pi.add_apply, hz i hi, add_zero]
      rfl
    have hsign : ∀ (u : Bool) (a : F), sign u (1+a) + sign u a = 0 := by decide
    simp only [g, hxi, Prod.fst_add, Prod.snd_add, zero_add]
    exact hsign _ _
  have hsign' : ∀ (u : Bool) (a : F), |sign u a| ≤ 1 := by decide
  calc
    |score f x + score f y| = |∑ i, g i| := by rw [score, score, ← Finset.sum_add_distrib]
    _ = |∑ i ∈ s, g i| := by
      rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hzero i hi)]
    _ ≤ ∑ i ∈ s, |g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (2 : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (abs_add_le _ _).trans ((add_le_add (hsign' _ _) (hsign' _ _)).trans (by decide))
    _ = 2 * (s.card : ℤ) := by simp [mul_comm]

private abbrev GrLabel (r : ℕ) := (Fin r × Bool) ⊕ Fin 2

private def gr_class (d : ℕ) (f : Fin r → Signs n b)
    (c : {x // Small d f x} → Fin 2) (i : GrLabel r) (x : Space n b) : Prop :=
  match i with
  | .inl (j, true) => 2 * (d : ℤ) < score (f j) x
  | .inl (j, false) => score (f j) x < -(2 * (d : ℤ))
  | .inr k => ∃ hx : Small d f x, c ⟨x, hx⟩ = k

private lemma gr_cover (d : ℕ) (f : Fin r → Signs n b)
    (c : {x // Small d f x} → Fin 2) (x : Space n b) :
    ∃ i : GrLabel r, gr_class d f c i x := by
  by_cases h : Small d f x
  · exact ⟨.inr (c ⟨x, h⟩), h, rfl⟩
  unfold Small at h
  obtain ⟨j, hj⟩ := not_forall.mp h
  rw [abs_le] at hj
  by_cases hp : 2 * (d : ℤ) < score (f j) x
  · exact ⟨.inl (j, true), hp⟩
  · exact ⟨.inl (j, false), show score (f j) x < -(2 * (d : ℤ)) by omega⟩

private lemma gr_avoid {D : Table n b l} {f : Fin r → Signs n b}
    {hg : Good D} {hn : 4 ≤ n} {c : {x // Small d f x} → Fin 2}
    (hc : ∀ x y, (gr_graph D d f hg hn).Adj x y → c x ≠ c y)
    (i : GrLabel r) (k : Fin l) (z : Space n b) (s : Finset (Fin n))
    (hs : s.card ≤ d) (hz : ∀ j ∉ s, z j = 0) :
    ∃ v ∈ ({step D k, gr_flip n b + z} : Set (Space n b)),
      ∀ x y, gr_class d f c i x → gr_class d f c i y → x + y ≠ v := by
  rcases i with ⟨j, u⟩|a
  · refine ⟨gr_flip n b + z, by simp, ?_⟩
    intro x y hx hy he
    have h := (abs_le.mp (gr_flip_score (f j) x y z s hz he))
    cases u <;> simp only [gr_class] at hx hy <;> omega
  · refine ⟨step D k, by simp, ?_⟩
    rintro x y ⟨hx, hcx⟩ ⟨hy, hcy⟩ he
    have hxy : y = x + step D k := by rw [← he, ← add_assoc, gr_twice, zero_add]
    exact hc ⟨x, hx⟩ ⟨y, hy⟩ ⟨k, hxy⟩ (hcx.trans hcy.symm)

/-- Each of the large-score classes misses a corrected flip and each of the two
remaining classes misses a step. Both witnesses can be put in any coset of
codimension at most `d`. -/
theorem partition_contra {n b l d r : ℕ} (D : Table n b l) (f : Fin r → Signs n b)
    (hn : d < n) (hg : Good D) (hh : Hits D d) (hs : Safe D d f) (hn4 : 4 ≤ n) :
    ∃ (N : ℕ) (A : Fin (2*r+2) → Set (Fin N → F)),
      (⋃ i, A i) = Set.univ ∧ Pairwise (Function.onFun Disjoint A) ∧
      ∀ i (S : AffineSubspace F (Fin N → F)), (S : Set (Fin N → F)) ⊆ A i + A i →
        ¬ N ≤ Module.finrank F S.direction + d := by
  classical
  obtain ⟨k₀, -⟩ := hh 0 0
  obtain ⟨c, hc⟩ := gr_two_color (gr_graph D d f hg hn4) (fun _ p => gr_walk_even p k₀ hs)
  choose a ha using gr_cover d f c
  let N := Module.finrank F (Space n b)
  have hN : d < N := lt_of_lt_of_le hn gr_dim_le
  let e : Space n b ≃ₗ[F] (Fin N → F) := (Module.finBasis F (Space n b)).equivFun
  let p : GrLabel r ≃ Fin (2*r+2) := Fintype.equivFinOfCardEq (by simp [GrLabel, mul_comm])
  let A (i : Fin (2*r+2)) := {v : Fin N → F | p (a (e.symm v)) = i}
  refine ⟨N, A, Set.eq_univ_of_forall ?_, ?_, ?_⟩
  · intro v
    exact Set.mem_iUnion.mpr ⟨p (a (e.symm v)), rfl⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  intro i S hS hdim
  obtain ⟨L, x, hx⟩ := gr_coset N e S hN hdim
  obtain ⟨k, hk⟩ := hh L x
  obtain ⟨z, s, hz, hsc, hzs⟩ := gr_sparse L (x - gr_flip n b)
  have hflip : L (gr_flip n b + z) = L x := by rw [map_add, hz, map_sub, add_comm, sub_add_cancel]
  obtain ⟨v, hv, hav⟩ := gr_avoid hc (p.symm i) k z s hsc hzs
  have hv' : L v = L x := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl
    · exact hk
    · exact hflip
  have hi : ∀ u ∈ A i, gr_class d f c (p.symm i) (e.symm u) := by
    intro u hu
    have he : a (e.symm u) = p.symm i := p.eq_symm_apply.mpr hu
    rw [← he]
    exact ha _
  obtain ⟨u, hu, w, hw, he⟩ := Set.mem_add.mp (hS (hx v hv'))
  apply hav (e.symm u) (e.symm w) (hi u hu) (hi w hw)
  rw [← map_add, he, LinearEquiv.symm_apply_apply]

end
end BlockPartition

namespace BlockPartition
noncomputable section
open scoped Classical

/-- The number of directions can grow almost linearly in the number of blocks. -/
theorem parameters (d : ℕ) :
    ∃ n b l m : ℕ, d < n ∧ 4 ≤ n ∧ 4 ∣ n ∧ n = 4 * m^2 ∧ 4 ≤ m ∧
      (4*d+1)^2 ≤ m ∧ 2^b = n^16 ∧ l ≤ n^2 ∧ l = 2^d * (n*(b+1)*(d+1)+2) := by
  let a := 2^d * 67 * (d+2) + (4*d+1)^2 + d + 4
  let m := 2^a
  let n := 4*m^2
  let b := (2 + a*2)*16
  let l := 2^d * (n*(b+1)*(d+1)+2)
  have ha : a < m := Nat.lt_two_pow_self
  have hm : 4 ≤ m := by unfold a at ha; omega
  have hd : d < m := by unfold a at ha; omega
  have hmn : m ≤ n := by unfold n; nlinarith
  refine ⟨n,b,l,m,hd.trans_le hmn,hm.trans hmn,⟨m^2,rfl⟩,rfl,hm,?_,?_,?_,rfl⟩
  · unfold a at ha
    omega
  · unfold b n m
    rw [pow_mul, pow_add, pow_mul]
    rfl
  · have hb : b+3 ≤ 67*m := by unfold b; omega
    have ha' : 2^d * 67 * (d+2) ≤ m := by unfold a at ha; omega
    have h : 2^d * (b+3) * (d+2) ≤ n := by
      calc
        _ ≤ 2^d * (67*m) * (d+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
        _ = (2^d * 67 * (d+2)) * m := by ring
        _ ≤ m*m := Nat.mul_le_mul_right _ ha'
        _ ≤ n := by unfold n; nlinarith
    have hn : 1 ≤ n := by omega
    calc
      l ≤ 2^d * (n*(b+3)*(d+2)) := by
        apply Nat.mul_le_mul_left
        nlinarith [Nat.zero_le (n*b), Nat.zero_le (n*d)]
      _ = n * (2^d * (b+3) * (d+2)) := by ring
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left n h

theorem miss_decay (t : ℝ) (ht' : t ≤ 1) (k : ℕ) :
    (1-t)^k * (1 + k*t) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr ht') _)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ k+1 by positivity) (sq_nonneg t)]

theorem hit_est (M d : ℕ) :
    (2:ℝ)^M * (1 - 1 / (2:ℝ)^d)^(2^d * (M+2)) ≤ 1/4 := by
  have hd : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have ht : 1/(2:ℝ)^d ≤ 1 := one_div_le_one_div_of_le (by norm_num) hd |>.trans (by norm_num)
  have h := miss_decay _ ht (2^d)
  push_cast at h
  rw [mul_one_div, div_self (by positivity)] at h
  rw [pow_mul]
  calc
    _ ≤ (2:ℝ)^M * (1/2)^(M+2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr ht) _) (by linarith) _
    _ = 1/4 := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

theorem pr_lt {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) (h : pr P < 1) :
    ∃ a, ¬ P a := by
  by_contra! bad
  have c : Fintype.card {x // P x} = Fintype.card α :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv bad)
  unfold pr at h
  rw [c, div_self (by positivity)] at h
  exact lt_irrefl _ h

theorem pr_union {α : Type} [Fintype α] (P Q : α → Prop) :
    pr (fun a => P a ∨ Q a) ≤ pr P + pr Q := by
  let B : Bool → α → Prop := fun i => if i then P else Q
  have h := pr_ex B
  rw [Fintype.sum_bool] at h
  apply le_trans _ h
  apply pr_mono
  rintro a (ha|ha)
  · exact ⟨true, ha⟩
  · exact ⟨false, ha⟩

end
end BlockPartition

namespace BlockPartition
noncomputable section

theorem estimate_quarter {x a : ℝ} {r s k : ℕ}
    (hx : 4 ≤ x) (ha : 0 ≤ a) (hu : a ≤ x ^ r) (hrs : r < s) (hk : k ≠ 0) :
    (a / x ^ s) ^ k ≤ 1 / 4 := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have h : a / x ^ s ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    calc
      a * 4 ≤ x ^ r * x := mul_le_mul hu hx (by norm_num) (by positivity)
      _ = x ^ (r + 1) := (pow_succ x r).symm
      _ ≤ x ^ s := pow_le_pow_right₀ hx1 hrs
  exact (pow_le_of_le_one (by positivity) (h.trans (by norm_num)) hk).trans h

theorem path_est (n b l : ℕ) (hn : 4 ≤ n) (he : 4 ∣ n) (hb : 2^b = n^16) (hl : l ≤ n^2) :
    (l : ℝ)^n * 2^n * (((n:ℝ)^2) / (2:ℝ)^b)^(n/2) ≤ 1/4 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ≤ n := le_trans (by norm_num) hn'
  have hb' : (2 : ℝ)^b = (n : ℝ)^16 := by exact_mod_cast hb
  have hl' : (l : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hl
  have hh : n = 2 * (n / 2) := by omega
  have hpow : ((l : ℝ) * 2)^n = (((l : ℝ) * 2)^2)^(n/2) := by
    rw [← pow_mul, ← hh]
  rw [← mul_pow, hpow, hb', ← mul_pow, ← mul_div_assoc]
  apply estimate_quarter (r := 8) hn' (by positivity) _ (by decide) (by omega)
  have hu : (l : ℝ) * 2 ≤ (n : ℝ)^3 := by
    exact (mul_le_mul hl' h2 (by norm_num) (by positivity)).trans_eq (pow_succ (n : ℝ) 2).symm
  calc
    _ ≤ ((n : ℝ)^3)^2 * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]

theorem safe_est (n b l d m : ℕ) (hn : n = 4 * m^2) (hm : 4 ≤ m)
    (hd : (4*d+1)^2 ≤ m) (hb : 2^b = n^16) (hl : l ≤ n^2) :
    ((2 : ℝ)^(b+1) * l * (((4 : ℝ)*d+1)/m)^128)^n ≤ 1/4 := by
  have hn' : (n : ℝ) = 4 * (m : ℝ)^2 := by exact_mod_cast hn
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hm'
  have hd' : ((4 : ℝ)*d+1)^2 ≤ m := by exact_mod_cast hd
  have hb' : (2 : ℝ)^b = (n : ℝ)^16 := by exact_mod_cast hb
  have hl' : (l : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hl
  have h2 : (2 : ℝ) ≤ n := by rw [hn']; nlinarith
  have hn0 : n ≠ 0 := by rw [hn]; positivity
  have hnm : (n : ℝ) ≤ (m : ℝ)^3 := by
    rw [hn', mul_comm]
    exact (mul_le_mul_of_nonneg_left hm' (by positivity)).trans_eq (pow_succ (m : ℝ) 2).symm
  have hu : (2 : ℝ)^(b+1) * l ≤ (m : ℝ)^57 := by
    rw [pow_succ, hb']
    calc
      _ ≤ (n : ℝ)^16 * n * (n : ℝ)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hl'
          (by positivity) (by positivity)
      _ = (n : ℝ)^19 := by rw [← pow_succ, ← pow_add]
      _ ≤ ((m : ℝ)^3)^19 := pow_le_pow_left₀ (by positivity) hnm 19
      _ = _ := by rw [← pow_mul]
  have hv : (((4 : ℝ)*d+1)/m)^2 ≤ 1 / m := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hm0, one_mul, sq (m : ℝ)]
    exact mul_le_mul_of_nonneg_right hd' hm0.le
  have hw : (((4 : ℝ)*d+1)/m)^128 ≤ 1 / (m : ℝ)^64 := by
    rw [show (128 : ℕ) = 2 * 64 from rfl, pow_mul]
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ (by positivity) hv 64
  calc
    _ ≤ ((2 : ℝ)^(b+1) * l * (1 / (m : ℝ)^64))^n :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw (by positivity)) n
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_one]
      exact estimate_quarter hm' (by positivity) hu (by decide) hn0

end
end BlockPartition

namespace BlockPartition
noncomputable section
open scoped Classical Pointwise
open Function

/-- A fixed palette suffices for arbitrarily large required codimension. -/
theorem counterexample (d : ℕ) :
    ∃ (N : ℕ) (A : Fin (2*128+2) → Set (Fin N → F)),
      (⋃ i, A i) = Set.univ ∧ Pairwise (Disjoint on A) ∧
      ∀ i (S : AffineSubspace F (Fin N → F)), (S : Set (Fin N → F)) ⊆ A i + A i →
        ¬ N ≤ Module.finrank F S.direction + d := by
  obtain ⟨n,b,l,m,hd,hn,he,hnm,hm,hdm,hb,hl,hl'⟩ := parameters d
  have h₁ : pr (fun D : Table n b l => ¬ Good D) ≤ 1/4 :=
    (path_bound he hn).trans (path_est n b l hn he hb hl)
  have h₂ : pr (fun D : Table n b l => ¬ Hits D d) ≤ 1/4 := by
    apply hit_bound.trans
    rw [hl']
    exact hit_est _ _
  have h₃ : pr (fun D : Table n b l => ¬ Good D ∨ ¬ Hits D d) < 1 :=
    (pr_union _ _).trans_lt (by linarith)
  obtain ⟨D,hD⟩ := pr_lt _ h₃
  push Not at hD
  have h₄ : pr (fun f : Fin 128 → Signs n b => ¬ Safe D d f) ≤ 1/4 :=
    (safe_bound D hD.1 hnm (by omega)).trans (safe_est n b l d m hnm hm hdm hb hl)
  obtain ⟨f,hf⟩ := pr_lt _ (h₄.trans_lt (by norm_num))
  exact partition_contra D f hd hD.1 hD.2 (not_not.mp hf) hn

end
end BlockPartition

theorem OMA.disproof : ¬ (type_of% @Green53.green_53) := by
  rintro ⟨c, hc⟩
  obtain ⟨N,A,hcover,hdis,havoid⟩ := BlockPartition.counterexample (c (2*128+2))
  obtain ⟨i,S,hS,hcodim⟩ := hc N (2*128+2) A hcover hdis
  exact havoid i S hS hcodim
