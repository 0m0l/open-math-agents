import OMAStatements.S_mo_415852
import Mathlib

open Filter Topology OMA.S_mo_415852

namespace F2Space
noncomputable section

abbrev I := Fin 2
abbrev G := FreeGroup I
abbrev gen : I → G := FreeGroup.of
abbrev len : G → ℕ := FreeGroup.norm
abbrev W := G → ℕ → G → ℝ

local instance : Countable G := Function.Injective.countable FreeGroup.toWord_injective

lemma finiteBall (r : ℕ) : Set.Finite {t : G | len t ≤ r} :=
  (List.finite_length_le (I × Bool) r).preimage FreeGroup.toWord_injective.injOn

def ball (r : ℕ) := (finiteBall r).toFinset

@[simp] lemma mem_ball {r : ℕ} {t : G} : t ∈ ball r ↔ len t ≤ r :=
  Set.Finite.mem_toFinset _

def Prob (r : ℕ) (p : G → ℝ) : Prop :=
  (∀ h, 0 ≤ p h) ∧ (∀ h, r < len h → p h = 0) ∧ ∑ h ∈ ball r, p h = 1

def Near (p q : G → ℝ) (b : ℝ) : Prop :=
  ∀ S : Finset G, ∑ h ∈ S, |p h - q h| ≤ b

def tr (s : G) (p : G → ℝ) (h : G) := p (s⁻¹ * h)

lemma Prob.le {r : ℕ} {p : G → ℝ} (hp : Prob r p) (S : Finset G) :
    ∑ h ∈ S, p h ≤ 1 := by
  classical
  calc
    _ ≤ ∑ h ∈ S ∪ ball r, p h :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun h _ _ => hp.1 h)
    _ = ∑ h ∈ ball r, p h := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro h _ hh
      exact hp.2.1 h (lt_of_not_ge (mt mem_ball.mpr hh))
    _ = 1 := hp.2.2

lemma Prob.one {r : ℕ} {p : G → ℝ} (hp : Prob r p) (h : G) : p h ≤ 1 := by
  simpa using hp.le {h}

lemma Prob.diam {r : ℕ} {p q : G → ℝ} (hp : Prob r p) (hq : Prob r q)
    (s : G) : Near p (tr s q) 2 := by
  intro S
  calc
    _ ≤ ∑ h ∈ S, (p h + q (s⁻¹ * h)) := by
      apply Finset.sum_le_sum
      intro h _
      unfold tr
      rw [abs_le]
      constructor <;> linarith [hp.1 h, hq.1 (s⁻¹ * h)]
    _ ≤ 2 := by
      rw [Finset.sum_add_distrib]
      have hq' := hq.le (S.map (Equiv.mulLeft s⁻¹).toEmbedding)
      rw [Finset.sum_map] at hq'
      change ∑ h ∈ S, q (s⁻¹ * h) ≤ 1 at hq'
      linarith [hp.le S]

lemma Near.shift {p q : G → ℝ} {b : ℝ} (hp : Near p q b) (s : G) :
    Near (tr s p) (tr s q) b := by
  intro S
  have h := hp (S.map (Equiv.mulLeft s⁻¹).toEmbedding)
  rw [Finset.sum_map] at h
  exact h

lemma Near.triangle {p q r : G → ℝ} {a b : ℝ} (h : Near p q a) (k : Near q r b) :
    Near p r (a+b) := by
  intro S
  refine le_trans ?_ (add_le_add (h S) (k S))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _

def err (r : ℕ) : ℝ := 2 / ((r : ℝ) + 1)

def Good (d : ℝ) (u : W) : Prop :=
  (∀ t r, Prob r (u t r)) ∧
  ∀ (i : I) t r, Near (u (gen i * t) r) (tr (gen i) (u t r)) (err r + d)

-- The path stays at its endpoint when it runs out of letters.
def pref (t : G) (k : ℕ) : G := FreeGroup.mk (t.toWord.take k)

lemma pref_step (i : I) (t : G) :
    (∀ k, pref (gen i * t) (k+1) = gen i * pref t k) ∨
    (∀ k, gen i * pref t (k+1) = pref (gen i * t) k) := by
  have eq : (gen i * t).toWord = (i,true) :: t.toWord ∨
      t.toWord = (i,false) :: (gen i * t).toWord := by
    rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, List.singleton_append,
      FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
    cases t.toWord with
    | nil => exact Or.inl rfl
    | cons a l =>
      rcases a with ⟨j,b⟩
      by_cases h : i = j
      · subst j
        cases b <;> simp
      · simp [h]
  rcases eq with he | he
  · left
    intro k
    unfold pref
    rw [he]
    rfl
  · right
    intro k
    unfold pref
    rw [he]
    have aux : ∀ (l : List (I × Bool)), gen i * FreeGroup.mk ((i,false) :: l) =
        FreeGroup.mk l := by
      intro l
      change gen i * ((gen i)⁻¹ * FreeGroup.mk l) = _
      rw [mul_inv_cancel_left]
    exact aux _

def atom (x h : G) : ℝ := if h = x then 1 else 0

lemma mass (x : G) (S : Finset G) : ∑ h ∈ S, atom x h = if x ∈ S then 1 else 0 := by
  simp [atom]

def paths (t : G) (r : ℕ) (h : G) : ℝ :=
  (∑ k ∈ Finset.range (r+1), atom (pref t k) h) / ((r : ℝ) + 1)

lemma paths_prob (t : G) (r : ℕ) : Prob r (paths t r) := by
  have bound (k : ℕ) (hk : k ∈ Finset.range (r+1)) : len (pref t k) ≤ r := by
    apply FreeGroup.norm_mk_le.trans
    rw [List.length_take]
    exact (min_le_left _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  refine ⟨fun h => ?_, fun h hh => ?_, ?_⟩
  · unfold paths atom
    positivity
  · unfold paths
    rw [Finset.sum_eq_zero, zero_div]
    intro k hk
    unfold atom
    rw [if_neg (show h ≠ pref t k by intro e; rw [e] at hh; exact (not_lt_of_ge (bound k hk)) hh)]
  · unfold paths
    rw [← Finset.sum_div, Finset.sum_comm]
    have aux (k : ℕ) (hk : k ∈ Finset.range (r+1)) :
        ∑ h ∈ ball r, atom (pref t k) h = 1 := by
      rw [mass, if_pos (mem_ball.mpr (bound k hk))]
    rw [Finset.sum_congr rfl aux]
    simp [div_self, show (r : ℝ) + 1 ≠ 0 by positivity]

lemma atom_shift (x h s : G) : atom x (s⁻¹ * h) = atom (s * x) h := by
  simp [atom, inv_mul_eq_iff_eq_mul]

lemma path_diff (i : I) (t : G) (r : ℕ) :
    ∃ x y : G, ∀ h, paths (gen i * t) r h - tr (gen i) (paths t r) h =
      (atom x h - atom y h) / ((r : ℝ) + 1) := by
  rcases pref_step i t with he | he
  · refine ⟨pref (gen i * t) 0, gen i * pref t r, fun h => ?_⟩
    unfold tr paths
    rw [← sub_div, Finset.sum_range_succ', Finset.sum_range_succ (fun k =>
      atom (pref t k) ((gen i)⁻¹ * h))]
    simp only [he, atom_shift]
    ring
  · refine ⟨pref (gen i * t) r, gen i * pref t 0, fun h => ?_⟩
    unfold tr paths
    rw [← sub_div, Finset.sum_range_succ, Finset.sum_range_succ' (fun k =>
      atom (pref t k) ((gen i)⁻¹ * h))]
    simp only [atom_shift, he]
    ring

lemma paths_good : Good 0 paths := by
  refine ⟨paths_prob, fun i t r S => ?_⟩
  obtain ⟨x,y,H⟩ := path_diff i t r
  simp only [H, abs_div, abs_of_pos (show (0:ℝ) < r + 1 by positivity),
    ← Finset.sum_div, add_zero, err]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ h ∈ S, (atom x h + atom y h) := by
      apply Finset.sum_le_sum
      intro h _
      unfold atom
      split_ifs <;> norm_num
    _ ≤ 2 := by
      rw [Finset.sum_add_distrib, mass, mass]
      split_ifs <;> norm_num

-- A finite permutation model of a ball, required to be exact only in its interior.
def L (n : ℕ) : ℕ := 2 ^ n
def E (n : ℕ) : ℝ := 4 / (L n : ℝ)

lemma Lpos (n : ℕ) : (0:ℝ) < L n := by unfold L; positivity

lemma Enext (n : ℕ) : E n = E (n+1) + 2 / (L n : ℝ) := by
  unfold E L
  push_cast
  rw [pow_succ]
  field_simp
  ring

abbrev B (n : ℕ) := {x : G // len x ≤ L n}
local instance (n : ℕ) : Finite (B n) := (finiteBall (L n)).to_subtype
def base (n : ℕ) : B n := ⟨1, by simp [len]⟩

lemma model (n : ℕ) (i : I) :
    ∃ σ : Equiv.Perm (B n), ∀ v : B n, len (gen i * v.val) ≤ L n →
      (σ v).val = gen i * v.val := by
  let U := {v : B n // len (gen i * v.val) ≤ L n}
  let f : U → B n := fun v => v.val
  let g : U → B n := fun v => ⟨gen i * v.val.val, v.property⟩
  have hf : Function.Injective f := Subtype.val_injective
  have hg : Function.Injective g := by
    intro u v h
    exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨σ, fun v hv => congrArg Subtype.val (hσ ⟨v,hv⟩)⟩

def phi (n : ℕ) : G →* Equiv.Perm (B n) :=
  FreeGroup.lift fun i => (model n i).choose

lemma model_pos (n : ℕ) (i : I) (x : B n) (h : len (gen i * x.val) ≤ L n) :
    (phi n (gen i) x).val = gen i * x.val := by
  simp only [phi, gen, FreeGroup.lift_apply_of]
  exact (model n i).choose_spec x h

lemma model_neg (n : ℕ) (i : I) (x : B n) (h : len ((gen i)⁻¹ * x.val) ≤ L n) :
    (phi n (gen i)⁻¹ x).val = (gen i)⁻¹ * x.val := by
  let y : B n := ⟨_, h⟩
  have hh : gen i * y.val = x.val := mul_inv_cancel_left _ _
  have hy : phi n (gen i) y = x := Subtype.ext
    ((model_pos n i y (hh.symm ▸ x.property)).trans hh)
  rw [map_inv, ← hy, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hy]

lemma model_word (n : ℕ) (l : List (I × Bool)) (h : l.length ≤ L n) :
    (phi n (FreeGroup.mk l) (base n)).val = FreeGroup.mk l := by
  induction l with
  | nil =>
    change (phi n 1 (base n)).val = 1
    rw [map_one]
    rfl
  | cons a l ih =>
    have ih' := ih (by simp only [List.length_cons] at h; omega)
    have hb : len (FreeGroup.mk (a :: l)) ≤ L n := FreeGroup.norm_mk_le.trans h
    rcases a with ⟨i,b⟩
    cases b
    · change (phi n ((gen i)⁻¹ * FreeGroup.mk l) (base n)).val = (gen i)⁻¹ * FreeGroup.mk l
      rw [map_mul, Equiv.Perm.mul_apply, model_neg, ih']
      rw [ih']
      exact hb
    · change (phi n (gen i * FreeGroup.mk l) (base n)).val = gen i * FreeGroup.mk l
      rw [map_mul, Equiv.Perm.mul_apply, model_pos, ih']
      rw [ih']
      exact hb

def Code (n : ℕ) := Equiv.Perm (B n) × Multiplicative (ZMod (n+1))
  deriving Group, Finite

local instance (n : ℕ) : TopologicalSpace (Code n) := ⊥
local instance (n : ℕ) : DiscreteTopology (Code n) := ⟨rfl⟩

def rho (n : ℕ) : G →* Code n where
  toFun g := (phi n g, 1)
  map_one' := by
    change (phi n 1, (1 : Multiplicative (ZMod (n+1)))) = (1, 1)
    rw [map_one]
  map_mul' g h := by
    change (phi n (g*h), (1 : Multiplicative (ZMod (n+1)))) =
      (phi n g * phi n h, 1 * 1)
    rw [map_mul, one_mul]

def site {n : ℕ} (z : Code n) (t : G) : B n := phi n t (z.1 (base n))
def label {n : ℕ} (z : Code n) : ℕ := z.2.toAdd.val
def reset (n j : ℕ) : Code n := (1, Multiplicative.ofAdd (j : ZMod (n+1)))

lemma reset_label {n j : ℕ} (h : j ≤ n) : label (reset n j) = j := by
  change (j : ZMod (n+1)).val = j
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma reset_site (n j : ℕ) (t : G) (h : len t ≤ L n) : (site (reset n j) t).val = t := by
  have H := model_word n t.toWord h
  rw [FreeGroup.mk_toWord] at H
  exact H

def weight {n : ℕ} (z : Code n) (t : G) : ℝ := 1 - len (site z t).val / (L n : ℝ)

lemma weight_mem {n : ℕ} (z : Code n) (t : G) : weight z t ∈ Set.Icc (0:ℝ) 1 := by
  unfold weight
  have h : (len (site z t).val : ℝ) ≤ L n := by exact_mod_cast (site z t).property
  exact ⟨sub_nonneg.mpr ((div_le_one (Lpos n)).mpr h), sub_le_self _ (by positivity)⟩

lemma model_edge {n : ℕ} (z : Code n) (i : I) (t : G) :
    (site z (gen i * t)).val = gen i * (site z t).val ∨
    (weight z (gen i * t) = 0 ∧ weight z t = 0) := by
  let x := site z t
  let y := site z (gen i * t)
  have hy : y = phi n (gen i) x := by simp only [x,y,site,map_mul,Equiv.Perm.mul_apply]
  by_cases hx : len (gen i * x.val) ≤ L n
  · exact Or.inl (by change y.val = _; rw [hy, model_pos n i x hx])
  by_cases hh : len ((gen i)⁻¹ * y.val) ≤ L n
  · have H := model_neg n i y hh
    rw [map_inv, show (phi n (gen i))⁻¹ y = x by rw [hy, Equiv.Perm.inv_def, Equiv.symm_apply_apply]] at H
    exact Or.inl (by change y.val = gen i * x.val; rw [H, mul_inv_cancel_left])
  have h₁ := FreeGroup.norm_mul_le (gen i) x.val
  have h₂ := FreeGroup.norm_mul_le (gen i)⁻¹ y.val
  have hi : len (gen i) = 1 := FreeGroup.norm_of i
  have hj : len (gen i)⁻¹ = 1 := FreeGroup.norm_inv_eq.trans hi
  change len _ ≤ len _ + len _ at h₁ h₂
  have ex : len x.val = L n := by have := x.property; omega
  have ey : len y.val = L n := by have := y.property; omega
  right
  change 1 - (len y.val : ℝ) / L n = 0 ∧ 1 - (len x.val : ℝ) / L n = 0
  rw [ex, ey, div_self (Lpos n).ne', sub_self]
  exact ⟨rfl,rfl⟩

lemma weight_change {n : ℕ} (z : Code n) (i : I) (t : G)
    (he : (site z (gen i * t)).val = gen i * (site z t).val) :
    |weight z (gen i * t) - weight z t| ≤ 1 / (L n : ℝ) := by
  let x := (site z t).val
  have a : len (gen i * x) ≤ 1 + len x := by
    simpa only [gen, FreeGroup.norm_of] using FreeGroup.norm_mul_le (gen i) x
  have b : len x ≤ 1 + len (gen i * x) := by
    simpa only [gen, FreeGroup.norm_inv_eq, FreeGroup.norm_of, inv_mul_cancel_left] using
      FreeGroup.norm_mul_le (gen i)⁻¹ (gen i * x)
  have a' : (len (gen i * x) : ℝ) ≤ 1 + len x := by exact_mod_cast a
  have b' : (len x : ℝ) ≤ 1 + len (gen i * x) := by exact_mod_cast b
  unfold weight
  rw [he, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos (Lpos n)]
  apply div_le_div_of_nonneg_right _ (Lpos n).le
  change |(len x : ℝ) - len (gen i * x)| ≤ _
  rw [abs_le]
  constructor <;> linarith

def mix (a : ℝ) (c u : G → ℝ) (h : G) : ℝ := a * c h + (1-a) * u h

lemma prob_mix {r : ℕ} {a : ℝ} {c u : G → ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : Prob r c) (hu : Prob r u) :
    Prob r (mix a c u) := by
  refine ⟨fun h => add_nonneg (mul_nonneg ha.1 (hc.1 h))
      (mul_nonneg (sub_nonneg.mpr ha.2) (hu.1 h)), fun h hh => ?_, ?_⟩
  · simp [mix, hc.2.1 h hh, hu.2.1 h hh]
  · simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hc.2.2, hu.2.2]
    ring

lemma near_mix {p q d b : ℝ} {c c' u u' : G → ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hc : Near c' c b) (hu : Near u' u (b+d)) (hr : Near c u 2) (hd : 0 ≤ d) :
    Near (mix p c' u') (mix q c u) (b+d+2*|p-q|) := by
  have h₁ := hp.1
  have h₂ := sub_nonneg.mpr hp.2
  intro S
  calc
    _ ≤ ∑ h ∈ S, (p * |c' h - c h| + (1-p) * |u' h - u h| +
        |p-q| * |c h - u h|) := by
      apply Finset.sum_le_sum
      intro h _
      have e : mix p c' u' h - mix q c u h =
          p * (c' h - c h) + (1-p) * (u' h - u h) + (p-q) * (c h - u h) := by
        unfold mix
        ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add (le_trans (abs_add_le _ _) ?_) ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂]
      · rw [abs_mul]
    _ ≤ p*b + (1-p)*(b+d) + |p-q| * 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hc S) h₁)
        (mul_le_mul_of_nonneg_left (hu S) h₂))
        (mul_le_mul_of_nonneg_left (hr S) (abs_nonneg _))
    _ ≤ _ := by nlinarith [mul_nonneg h₁ hd]

abbrev Y := ↥{u : W | Good 0 u}

local instance : Nonempty Y := ⟨⟨paths,paths_good⟩⟩
def sample (j : ℕ) : W := (TopologicalSpace.denseSeq Y j).val
lemma sample_good (j : ℕ) : Good 0 (sample j) := (TopologicalSpace.denseSeq Y j).property

def step {n : ℕ} (z : Code n) (u : W) : W := fun t r =>
  mix (weight z t) (sample (label z) (site z t).val r) (u t r)

lemma step_good {n : ℕ} (z : Code n) {u : W} (hu : Good (E (n+1)) u) :
    Good (E n) (step z u) := by
  have hE : 0 ≤ E (n+1) := by unfold E; positivity
  have h := sample_good (label z)
  refine ⟨fun t r => prob_mix (weight_mem z t) (h.1 _ _) (hu.1 _ _), ?_⟩
  intro i t r
  have hU := hu.2 i t r
  rcases model_edge z i t with he | ⟨ha,hb⟩
  · have hC := h.2 i (site z t).val r
    rw [add_zero, ← he] at hC
    have hD := (h.1 (site z t).val r).diam (hu.1 t r) 1
    rw [show tr 1 (u t r) = u t r by funext a; simp [tr]] at hD
    have hM := near_mix (weight_mem z (gen i * t)) (q := weight z t)
      hC hU (hD.shift (gen i)) hE
    intro S
    refine le_trans (hM S) ?_
    rw [Enext n, ← add_assoc]
    have hw := mul_le_mul_of_nonneg_left (weight_change z i t he) (by norm_num : (0:ℝ) ≤ 2)
    rw [← mul_div_assoc, mul_one] at hw
    exact add_le_add le_rfl hw
  · intro S
    have hle : err r + E (n+1) ≤ err r + E n := by
      rw [Enext n]
      have : 0 < (2:ℝ) / L n := div_pos (by norm_num) (Lpos _)
      linarith
    simpa only [step, tr, mix, ha, hb, zero_mul, zero_add, sub_zero, one_mul] using
      (hU S).trans hle

-- Closed constraints and compactness in the pointwise topology.
lemma closed_all {A : Type} [TopologicalSpace A] {J : Sort*} {P : A → J → Prop}
    (h : ∀ j, IsClosed {x | P x j}) : IsClosed {x | ∀ j, P x j} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma closed_and {A : Type} [TopologicalSpace A] {P Q : A → Prop}
    (h : IsClosed {x | P x}) (k : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} :=
  h.inter k

lemma closed_good {A : Type} [TopologicalSpace A] {u : A → W} {d : A → ℝ}
    (hu : Continuous u) (hd : Continuous d) : IsClosed {x | Good (d x) (u x)} := by
  unfold Good Prob Near tr
  apply closed_and
  · apply closed_all; intro t
    apply closed_all; intro r
    apply closed_and
    · apply closed_all; intro h
      apply isClosed_le continuous_const
      fun_prop
    · apply closed_and
      · apply closed_all; intro h
        apply closed_all; intro _
        apply isClosed_eq _ continuous_const
        fun_prop
      · apply isClosed_eq _ continuous_const
        fun_prop
  · apply closed_all; intro i
    apply closed_all; intro t
    apply closed_all; intro r
    apply closed_all; intro S
    apply isClosed_le
    · fun_prop
    · exact continuous_const.add hd

lemma compact_good (d : ℝ) : IsCompact {u | Good d u} := by
  refine (isCompact_Icc (a := (0 : W)) (b := (fun _ _ _ => 1 : W))).of_isClosed_subset
    (closed_good continuous_id continuous_const) ?_
  exact fun _ h => ⟨fun t r i => (h.1 t r).1 i, fun t r i => (h.1 t r).one i⟩

set_option maxHeartbeats 800000 in
lemma step_cont {A : Type} [TopologicalSpace A] {n : ℕ} {z : A → Code n} {u : A → W}
    (hz : Continuous z) (hu : Continuous u) : Continuous fun x => step (z x) (u x) := by
  apply continuous_pi; intro t
  apply continuous_pi; intro r
  apply continuous_pi; intro h
  have hw : Continuous (fun x => weight (z x) t) :=
    (continuous_of_discreteTopology (f := fun k : Code n => weight k t)).comp hz
  have hs : Continuous (fun x => sample (label (z x)) (site (z x) t).val r h) :=
    (continuous_of_discreteTopology (f := fun k : Code n =>
      sample (label k) (site k t).val r h)).comp hz
  have hv : Continuous (fun x => u x t r h) :=
    (continuous_apply h).comp ((continuous_apply r).comp ((continuous_apply t).comp hu))
  exact (hw.mul hs).add ((continuous_const.sub hw).mul hv)

abbrev Z := (n : ℕ) → Code n
abbrev A := ℕ → W

def coherent (z : Z) (u : A) : Prop := ∀ n, u n = step (z n) (u (n+1))

def space : Set (Z × A) := {x | (∀ n, Good (E n) (x.2 n)) ∧ coherent x.1 x.2}

abbrev X := ↥space

lemma compact_fields : IsCompact {u : A | ∀ n, Good (E n) (u n)} :=
  isCompact_pi_infinite (s := fun n => {u | Good (E n) u}) (fun n => compact_good (E n))

local instance : CompactSpace X := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsClosed {x : Z × A | coherent x.1 x.2} := by
    unfold coherent
    apply closed_all; intro n
    exact isClosed_eq (by fun_prop) (step_cont (by fun_prop) (by fun_prop))
  have he : space = (Set.univ ×ˢ {u : A | ∀ n, Good (E n) (u n)}) ∩
      {x : Z × A | coherent x.1 x.2} := by
    ext x
    simp [space]
  rw [he]
  exact (isCompact_univ.prod compact_fields).inter_right hc

-- Recompute k levels with the specified choices and unchanged terminal field.
def fold (z : Z) (u : A) : ℕ → ℕ → W
  | 0, n => u n
  | k+1, n => step (z n) (fold z u k (n+1))

def splice (z : Z) (u : A) (M : ℕ) : A := fun n => fold z u (M-n) n

lemma splice_above (z : Z) (u : A) {M n : ℕ} (h : M ≤ n) :
    splice z u M n = u n := by simp [splice, Nat.sub_eq_zero_of_le h, fold]

lemma splice_below (z : Z) (u : A) {M n : ℕ} (h : n < M) :
    splice z u M n = step (z n) (splice z u M (n+1)) := by
  unfold splice
  rw [show M-n = M-(n+1)+1 by omega, fold]

lemma splice_good (z : Z) {u : A} (hu : ∀ n, Good (E n) (u n)) (M n : ℕ) :
    Good (E n) (splice z u M n) := by
  suffices ∀ k n, Good (E n) (fold z u k n) from this (M-n) n
  intro k
  induction k with
  | zero => exact hu
  | succ k ih => exact fun n => step_good (z n) (ih (n+1))

lemma splice_cont {T : Type} [TopologicalSpace T] {z : T → Z} {u : T → A}
    (hz : Continuous z) (hu : Continuous u) (M : ℕ) :
    Continuous fun x => splice (z x) (u x) M := by
  have hf (k n : ℕ) : Continuous fun x => fold (z x) (u x) k n := by
    induction k generalizing n with
    | zero => exact (continuous_apply n).comp hu
    | succ k ih => exact step_cont ((continuous_apply n).comp hz) (ih (n+1))
  exact continuous_pi fun n => hf _ n

local instance : Nonempty X := by
  let u : A := fun _ => paths
  have hu (n : ℕ) : Good (E n) (u n) := by
    refine ⟨paths_prob, fun i t r S => (paths_good.2 i t r S).trans ?_⟩
    gcongr
    unfold E
    positivity
  obtain ⟨v,hv,σ,hs,hlim⟩ := compact_fields.tendsto_subseq
    (x := fun m => splice 1 u m) (splice_good 1 hu)
  refine ⟨⟨(1,v),hv,?_⟩⟩
  intro n
  have hc : IsClosed {w : A | w n = step ((1:Z) n) (w (n+1))} :=
    isClosed_eq (continuous_apply n) (step_cont continuous_const (continuous_apply _))
  apply hc.mem_of_tendsto hlim
  filter_upwards [hs.tendsto_atTop.eventually (eventually_gt_atTop n)] with m hm
  exact splice_below 1 u hm

-- The free group shifts on the right in the site variable.
def shift (g : G) (u : W) : W := fun t => u (t*g)

lemma shift_step {n : ℕ} (g : G) (z : Code n) (u : W) :
    shift g (step z u) = step (rho n g * z) (shift g u) := by
  have he (t : G) : site (rho n g * z) t = site z (t*g) := by
    change phi n t (phi n g (z.1 (base n))) = phi n (t*g) (z.1 (base n))
    rw [map_mul]
    rfl
  have hj : label (rho n g * z) = label z := by
    change (1 * z.2).toAdd.val = z.2.toAdd.val
    rw [one_mul]
  funext t r
  simp only [step, shift, weight, he, hj]

def move (g : G) (x : X) : X := by
  refine ⟨(fun n => rho n g * x.val.1 n, fun n => shift g (x.val.2 n)), ?_, ?_⟩
  · intro n
    have h := x.property.1 n
    refine ⟨fun t r => h.1 (t*g) r, ?_⟩
    intro i t r
    simpa only [shift, mul_assoc] using h.2 i (t*g) r
  · intro n
    change shift g (x.val.2 n) = step (rho n g * x.val.1 n) (shift g (x.val.2 (n+1)))
    rw [x.property.2 n, shift_step]

lemma X_ext {x y : X} (hz : ∀ n, x.val.1 n = y.val.1 n)
    (hu : ∀ᶠ n in atTop, x.val.2 n = y.val.2 n) : x = y := by
  apply Subtype.ext
  refine Prod.ext (funext hz) (funext fun n => ?_)
  obtain ⟨m,hm⟩ := eventually_atTop.1 hu
  suffices ∀ k i, m ≤ i+k → x.val.2 i = y.val.2 i from this m n (by omega)
  intro k
  induction k with
  | zero => exact fun i h => hm i h
  | succ k ih =>
    intro i hi
    rw [x.property.2 i, y.property.2 i, hz i, ih (i+1) (by omega)]

local instance freeAction : MulAction G X where
  smul := move
  one_smul x := by
    apply X_ext
    · intro n
      change rho n 1 * x.val.1 n = _
      rw [map_one, one_mul]
    · exact Eventually.of_forall fun n => funext fun t =>
        congrArg (x.val.2 n) (mul_one t)
  mul_smul g h x := by
    apply X_ext
    · intro n
      change rho n (g*h) * x.val.1 n = rho n g * (rho n h * x.val.1 n)
      rw [map_mul, mul_assoc]
    · exact Eventually.of_forall fun n => funext fun t =>
        congrArg (x.val.2 n) (mul_assoc t g h).symm

lemma eval_z (n : ℕ) : Continuous (fun x : X => x.val.1 n) :=
  (continuous_apply n).comp continuous_subtype_val.fst

lemma eval_u (n : ℕ) : Continuous (fun x : X => x.val.2 n) :=
  (continuous_apply n).comp continuous_subtype_val.snd

lemma eval_p (n : ℕ) (t : G) (r : ℕ) (h : G) :
    Continuous (fun x : X => x.val.2 n t r h) :=
  (continuous_apply h).comp ((continuous_apply r).comp ((continuous_apply t).comp (eval_u n)))

local instance freeContinuous : ContinuousConstSMul G X where
  continuous_const_smul g := by
    change Continuous (move g)
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply continuous_pi; intro n
      exact (continuous_of_discreteTopology (f := fun z : Code n => rho n g * z)).comp (eval_z n)
    · apply continuous_pi; intro n
      apply continuous_pi; intro t
      exact (continuous_apply (t*g)).comp (eval_u n)

-- The elements of H have finite support.
def edits : Subgroup Z where
  carrier := {h | ∀ᶠ n in atTop, h n = 1}
  one_mem' := Eventually.of_forall (fun _ => rfl)
  mul_mem' := by
    intro a b ha hb
    filter_upwards [ha,hb] with n h₁ h₂
    rw [Pi.mul_apply, h₁, h₂, one_mul]
  inv_mem' := by
    intro a ha
    filter_upwards [ha] with n h
    rw [Pi.inv_apply, h, inv_one]

abbrev H := ↥edits

lemma cutoff (h : H) : ∃ m : ℕ, ∀ n ≥ m, h.val n = 1 := eventually_atTop.1 h.property

local instance countH : Countable H := by
  let f (h : H) : Σ m : ℕ, (i : Fin m) → Code i.val :=
    ⟨(cutoff h).choose, fun i => h.val i.val⟩
  apply Function.Injective.countable (f := f)
  intro a b h
  have hd (v : H) (n : ℕ) :
      v.val n = (if hn : n < (f v).1 then (f v).2 ⟨n,hn⟩ else 1) := by
    split
    · rfl
    · rename_i hn
      exact (cutoff v).choose_spec n (le_of_not_gt hn)
  apply Subtype.ext
  funext n
  rw [hd a n, hd b n, h]

def rewriteZ (h : H) (x : X) : Z := x.val.1 * h.val⁻¹

def edit (h : H) (x : X) : X := by
  let M := (cutoff h).choose
  let z := rewriteZ h x
  let u := x.val.2
  refine ⟨(z, splice z u M), splice_good z x.property.1 M, ?_⟩
  intro n
  change splice z u M n = step (z n) (splice z u M (n+1))
  by_cases hn : n < M
  · exact splice_below z u hn
  have he : z n = x.val.1 n := by
    change x.val.1 n * (h.val n)⁻¹ = _
    rw [(cutoff h).choose_spec n (le_of_not_gt hn), inv_one, mul_one]
  rw [splice_above z u (by omega : M ≤ n), splice_above z u (by omega : M ≤ n+1), he]
  exact x.property.2 n

lemma edit_tail (h : H) (x : X) : ∀ᶠ n in atTop, (edit h x).val.2 n = x.val.2 n := by
  filter_upwards [eventually_ge_atTop (cutoff h).choose] with n hn
  exact splice_above (rewriteZ h x) x.val.2 hn

local instance editAction : MulAction H X where
  smul := edit
  one_smul x := by
    refine X_ext ?_ (edit_tail 1 x)
    intro n
    change x.val.1 n * (1 : Code n)⁻¹ = x.val.1 n
    rw [inv_one, mul_one]
  mul_smul h k x := by
    apply X_ext
    · intro n
      change x.val.1 n * (h.val n * k.val n)⁻¹ =
        x.val.1 n * (k.val n)⁻¹ * (h.val n)⁻¹
      rw [mul_inv_rev, mul_assoc]
    · filter_upwards [edit_tail (h*k) x, edit_tail h (edit k x), edit_tail k x] with n a b c
      exact a.trans (b.trans c).symm

local instance editContinuous : ContinuousConstSMul H X where
  continuous_const_smul h := by
    have hc : Continuous (rewriteZ h) := by
      apply continuous_pi; intro n
      exact (continuous_of_discreteTopology (f := fun z : Code n => z * (h.val n)⁻¹)).comp
        (eval_z n)
    exact (hc.prodMk (splice_cont hc continuous_subtype_val.snd (cutoff h).choose)).subtype_mk
      (fun x => (edit h x).property)

lemma commute (g : G) (h : H) (x : X) : g • (h • x) = h • (g • x) := by
  apply X_ext
  · intro n
    exact (mul_assoc (rho n g) (x.val.1 n) (h.val n)⁻¹).symm
  · filter_upwards [edit_tail h x, edit_tail h (move g x)] with n a b
    exact (congrArg (shift g) a).trans b.symm

-- Every target field sequence has a limiting array of zero excess error.
lemma Ltends : Tendsto L atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))

lemma Etends : Tendsto E atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).comp Ltends

lemma targets (y : X) :
    ∃ (w : W) (N j : ℕ → ℕ), Tendsto N atTop atTop ∧ (∀ i, j i ≤ N i) ∧
      Tendsto (fun i => y.val.2 (N i)) atTop (𝓝 w) ∧
      Tendsto (fun i => sample (j i)) atTop (𝓝 w) := by
  have he (n : ℕ) : E n ≤ 4 := by
    have h : (1:ℝ) ≤ L n := by unfold L; push_cast; exact one_le_pow₀ (by norm_num)
    exact div_le_self (by norm_num) h
  have bound (n : ℕ) : Good 4 (y.val.2 n) :=
    ⟨(y.property.1 n).1, fun i t r S => ((y.property.1 n).2 i t r S).trans
      (by linarith [he n])⟩
  obtain ⟨w,_,σ,hs,hw⟩ := (compact_good 4).tendsto_subseq (x := y.val.2) bound
  have hw0 : Good 0 w := by
    have hc : IsClosed {a : W × ℝ | Good a.2 a.1} :=
      closed_good continuous_fst continuous_snd
    exact hc.mem_of_tendsto (hw.prodMk_nhds (Etends.comp hs.tendsto_atTop))
      (Eventually.of_forall fun i => y.property.1 (σ i))
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp
    (TopologicalSpace.denseRange_denseSeq Y ⟨w,hw0⟩)
  choose j hj using hv
  have ht : Tendsto (fun i => i + j i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i (j i)) tendsto_id
  refine ⟨w, fun i => σ (i + j i), j, hs.tendsto_atTop.comp ht,
    fun i => (Nat.le_add_left _ _).trans (hs.id_le _), hw.comp ht, ?_⟩
  apply (tendsto_subtype_rng.mp hlim).congr'
  exact Eventually.of_forall fun i => congrArg Subtype.val (hj i).symm

lemma prescribe (x : X) (a : Z) (N : ℕ) :
    ∃ h : H, ∀ n ≤ N, (edit h x).val.1 n = a n := by
  let b : Z := fun n => if n ≤ N then (a n)⁻¹ * x.val.1 n else 1
  have hb : b ∈ edits := by
    show ∀ᶠ n in atTop, b n = 1
    filter_upwards [eventually_gt_atTop N] with n hn
    exact if_neg hn.not_ge
  refine ⟨⟨b,hb⟩, fun n hn => ?_⟩
  change x.val.1 n * (b n)⁻¹ = _
  simp [b, hn]

lemma steer (x y : X) (N j : ℕ) :
    ∃ h : H, (∀ n < N, (edit h x).val.1 n = y.val.1 n) ∧
      (edit h x).val.1 N = reset N j := by
  let a : Z := fun n => if n < N then y.val.1 n else reset n j
  obtain ⟨h,hh⟩ := prescribe x a N
  exact ⟨h, fun n hn => (hh n hn.le).trans (if_pos hn),
    (hh N le_rfl).trans (if_neg (lt_irrefl N))⟩

lemma propagate (x y : X) {N n : ℕ} (hz : ∀ k < N, x.val.1 k = y.val.1 k)
    (hn : n ≤ N) (t : G) (r : ℕ) (a : G) :
    |x.val.2 n t r a - y.val.2 n t r a| ≤ |x.val.2 N t r a - y.val.2 N t r a| := by
  induction hn using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ n hn ih =>
    refine le_trans ?_ ih
    rw [x.property.2 n, y.property.2 n, hz n hn]
    simp only [step, mix, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    have hw := weight_mem (y.val.1 n) t
    rw [abs_of_nonneg (sub_nonneg.mpr hw.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hw.1)

lemma steer_error (x : X) {N j : ℕ} (hz : x.val.1 N = reset N j) (hj : j ≤ N)
    {t : G} (ht : len t ≤ L N) (r : ℕ) (a : G) :
    |x.val.2 N t r a - sample j t r a| ≤ (len t : ℝ) / L N := by
  have hu := (x.property.1 (N+1)).1 t r
  have hv := (sample_good j).1 t r
  rw [x.property.2 N, hz]
  simp only [step, mix, weight, reset_label hj, reset_site N j t ht]
  have h : |x.val.2 (N+1) t r a - sample j t r a| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hu.1 a, hv.one a], by linarith [hv.1 a, hu.one a]⟩
  set d := (len t : ℝ) / L N
  rw [show (1-d) * sample j t r a + (1-(1-d)) * x.val.2 (N+1) t r a - sample j t r a =
      d * (x.val.2 (N+1) t r a - sample j t r a) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ d by unfold d; positivity)]
  exact mul_le_of_le_one_right (by unfold d; positivity) h

lemma minimal (x : X) : Dense {y : X | ∃ h : H, h • x = y} := by
  intro y
  obtain ⟨w,N,j,hN,hj,hu,hv⟩ := targets y
  choose h hz hr using fun i => steer x y (N i) (j i)
  let f := fun i => edit (h i) x
  refine mem_closure_iff_seq_limit.mpr ⟨f, fun i => ⟨h i,rfl⟩, ?_⟩
  apply tendsto_subtype_rng.mpr
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro n
    exact tendsto_const_nhds.congr'
      ((hN.eventually (eventually_gt_atTop n)).mono fun i hi => (hz i n hi).symm)
  · apply tendsto_pi_nhds.mpr; intro n
    apply tendsto_pi_nhds.mpr; intro t
    apply tendsto_pi_nhds.mpr; intro r
    apply tendsto_pi_nhds.mpr; intro a
    have H1 : Tendsto (fun i => |sample (j i) t r a - y.val.2 (N i) t r a|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        (((hv.apply_nhds t).apply_nhds r |>.apply_nhds a).sub
          ((hu.apply_nhds t).apply_nhds r |>.apply_nhds a)).abs
    have H2 := (tendsto_const_div_atTop_nhds_zero_nat (len t : ℝ)).comp (Ltends.comp hN)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [Real.norm_eq_abs]
    have H3 := H2.add H1
    rw [zero_add] at H3
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ H3
    filter_upwards [hN.eventually (eventually_ge_atTop n),
      (Ltends.comp hN).eventually (eventually_ge_atTop (len t))] with i hi hti
    exact (propagate (f i) y (hz i) hi t r a).trans
      ((abs_sub_le _ (sample (j i) t r a) _).trans
        (add_le_add (steer_error (f i) (hr i) (hj i) hti r a) le_rfl))

-- Bounds for arbitrary words follow by composing the generator bounds.
lemma word_bound (g : G) : ∃ C : ℝ, ∀ (n : ℕ) (u : W), Good (E n) u → ∀ t,
    Near (u (g*t) n) (tr g (u t n)) (C * (err n + E n)) := by
  induction g using FreeGroup.induction_on with
  | C1 =>
    refine ⟨0, fun n u _ t S => ?_⟩
    simp [tr]
  | of i =>
    refine ⟨1, fun n u hu t => ?_⟩
    rw [one_mul]
    exact hu.2 i t n
  | inv_of i ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨C, fun n u hu t S => ?_⟩
    have h := (hC n u hu ((gen i)⁻¹*t)).shift (gen i)⁻¹ S
    simp only [tr, inv_inv, inv_mul_cancel_left, mul_inv_cancel_left] at h
    simpa only [gen, tr, inv_inv, abs_sub_comm] using h
  | mul g h hg hh =>
    obtain ⟨C,hC⟩ := hg
    obtain ⟨D,hD⟩ := hh
    refine ⟨C+D, fun n u hu t => ?_⟩
    rw [add_mul, mul_assoc]
    have ht : tr (g*h) (u t n) = tr g (tr h (u t n)) := by
      funext a
      simp only [tr, mul_inv_rev, mul_assoc]
    rw [ht]
    exact (hC n u hu (h*t)).triangle ((hD n u hu t).shift g)

def mu (n : ℕ) (x : X) := x.val.2 n 1 n

lemma mu_prob (n : ℕ) (x : X) : Prob n (mu n x) := (x.property.1 n).1 1 n

lemma mu_zero (n : ℕ) (x : X) (h : G) (hh : h ∉ ball n) : mu n x h = 0 :=
  (mu_prob n x).2.1 h (lt_of_not_ge (mt mem_ball.mpr hh))

lemma amenable : IsTopologicallyAmenable G X := by
  refine ⟨mu, fun n x => (mu_prob n x).1, ?_, ?_, ?_⟩
  · intro n x
    exact ⟨summable_of_ne_finset_zero (mu_zero n x),
      (tsum_eq_sum (mu_zero n x)).trans (mu_prob n x).2.2⟩
  · intro n x ε hε
    let f := fun y : X => ∑ h ∈ ball n, |mu n y h - mu n x h|
    have hc : Continuous f :=
      continuous_finsetSum _ fun h _ => ((eval_p n 1 n h).sub continuous_const).abs
    have hx : f x < ε := by simpa [f] using hε
    refine ⟨{y | f y < ε}, (isOpen_lt hc continuous_const).mem_nhds hx, fun y hy => ?_⟩
    rw [tsum_eq_sum (s := ball n) (fun h hh => by rw [mu_zero n y h hh, mu_zero n x h hh,
      sub_self, abs_zero])]
    exact hy
  · intro g ε hε
    obtain ⟨C,hC⟩ := word_bound g
    have ht : Tendsto err atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ => (2:ℝ) / ((n:ℝ) + 1)) atTop (𝓝 0)
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    have hlim : Tendsto (fun n => C * (err n + E n)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (ht.add Etends).const_mul C
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨N, fun n hn x => lt_of_le_of_lt ?_ (hN n hn)⟩
    have h := hC n (x.val.2 n) (x.property.1 n) 1
    rw [mul_one] at h
    have hm : mu n (g • x) = x.val.2 n g n := by
      change x.val.2 n (1*g) n = _
      rw [one_mul]
    rw [hm]
    exact Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) h

theorem finish : type_of% @OMA.S_mo_415852.main := by
  exact ⟨H, inferInstance, countH, X, inferInstance, inferInstance, inferInstance,
    inferInstance, freeAction, editAction, freeContinuous, editContinuous, commute,
    amenable, minimal⟩

end
end F2Space

open F2Space

theorem OMA.solution : type_of% @OMA.S_mo_415852.main := F2Space.finish
