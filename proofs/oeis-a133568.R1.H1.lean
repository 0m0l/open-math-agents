import OMAReductions.R_oeis_a133568_R1
import Mathlib

-- Step oeis-a133568.R1.H1
-- Credit: @qtyan0721
-- The split into two classes of outputs was suggested by @sunidhiashtekar
-- in #219922. We use arbitrary injections and simultaneous specialization.

namespace RowRestriction

open OMA.S_oeis_a133568 Finset Filter MvPolynomial
variable {n m : ℕ}

abbrev Row (n : ℕ) := Fin n → ℕ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

noncomputable def ev (r : Row n) : Poly n →+* ℚ := eval (fun i => (r i : ℚ))

/-- Avoid finitely many proper polynomial zero sets with positive integer inputs. -/
def gen (n : ℕ) : Filter (Row n) where
  sets := {s | ∃ p : Poly n, p ≠ 0 ∧ ∀ r, ev r p ≠ 0 → r ∈ s}
  univ_sets := ⟨1, one_ne_zero, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨p,hp,h⟩ hst
    exact ⟨p,hp,fun r hr => hst (h r hr)⟩
  inter_sets := by
    rintro s t ⟨p,hp,h⟩ ⟨q,hq,g⟩
    refine ⟨p*q, mul_ne_zero hp hq, fun r hr => ?_⟩
    rw [map_mul] at hr
    exact ⟨h r (left_ne_zero_of_mul hr), g r (right_ne_zero_of_mul hr)⟩

theorem avoid {p : Poly n} (hp : p ≠ 0) : ∀ᶠ r in gen n, ev r p ≠ 0 :=
  ⟨p,hp,fun _ h => h⟩

instance gen_neBot : NeBot (gen n) := by
  rw [Filter.neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨p,hp,h⟩
  apply hp
  let c : ℕ → ℚ := fun k => (k : ℚ)
  have hi : Function.Injective c := Nat.cast_injective
  apply MvPolynomial.funext_set (fun _ => Set.range c) (fun _ => Set.infinite_range_of_injective hi)
  intro x hx
  choose r hr using fun i => hx i (Set.mem_univ i)
  have he : (fun i => (r i : ℚ)) = x := funext hr
  rw [← he, map_zero]
  exact Classical.byContradiction fun hn => h r hn

theorem positive : ∀ᶠ r in gen n, ∀ i, 0 < r i := by
  apply eventually_all.mpr
  intro i
  filter_upwards [avoid (X_ne_zero (R := ℚ) i)] with r hr
  simp [ev] at hr
  exact Nat.pos_of_ne_zero hr

def bump (i : Fin n) (r : Row n) : Row n := fun j => r j + if j = i then 1 else 0

theorem bump_gen (i : Fin n) {P : Row n → Prop} (h : ∀ᶠ r in gen n, P r) :
    ∀ᶠ r in gen n, P (bump i r) := by
  obtain ⟨p,hp,h⟩ := h
  let d : Fin n → ℚ := fun j => if j = i then 1 else 0
  let q := bind₁ (fun j => X j + C (d j)) p
  have hq (x : Fin n → ℚ) : eval x q = eval (fun j => x j + d j) p := by
    change aeval x (bind₁ _ p) = aeval _ p
    rw [aeval_bind₁]
    simp
  have hn : q ≠ 0 := by
    intro h0
    apply hp
    apply MvPolynomial.funext_set (fun _ => Set.range (fun k : ℕ => (k : ℚ))) (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro x _
    simpa [h0] using (hq (fun j => x j - d j)).symm
  filter_upwards [avoid hn] with r hr
  apply h
  unfold ev at *
  rw [hq] at hr
  simpa [bump, d] using hr

variable {r u : Row n} {f g : Row n → ℚ}

/-- The fraction is valid at the original row and wherever its guard is nonzero. -/
def Rep (r : Row n) (f : Row n → ℚ) : Prop :=
  ∃ p q : Poly n, ev r q ≠ 0 ∧ ∀ x, ev x q ≠ 0 → f x = ev x p / ev x q

theorem Rep.zero (r : Row n) : Rep r (fun _ => 0) :=
  ⟨0,1,by simp,fun _ _ => by simp⟩

theorem Rep.add (a : Rep r f) (b : Rep r g) : Rep r (fun x => f x + g x) := by
  obtain ⟨p,q,hq,hf⟩ := a
  obtain ⟨s,t,ht,hg⟩ := b
  refine ⟨p*t+s*q,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,fun x h => ?_⟩
  rw [map_mul] at h
  dsimp only
  rw [hf x (left_ne_zero_of_mul h), hg x (right_ne_zero_of_mul h), map_add, map_mul,
    map_mul, map_mul, div_add_div _ _ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  ring

theorem Rep.sub (a : Rep r f) (b : Rep r g) : Rep r (fun x => f x - g x) := by
  obtain ⟨p,q,hq,hf⟩ := a
  obtain ⟨s,t,ht,hg⟩ := b
  refine ⟨p*t-s*q,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,fun x h => ?_⟩
  rw [map_mul] at h
  dsimp only
  rw [hf x (left_ne_zero_of_mul h), hg x (right_ne_zero_of_mul h), map_sub, map_mul,
    map_mul, map_mul, div_sub_div _ _ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  ring

theorem Rep.mul (a : Rep r f) (b : Rep r g) : Rep r (fun x => f x * g x) := by
  obtain ⟨p,q,hq,hf⟩ := a
  obtain ⟨s,t,ht,hg⟩ := b
  refine ⟨p*s,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,fun x h => ?_⟩
  rw [map_mul] at h
  dsimp only
  rw [hf x (left_ne_zero_of_mul h), hg x (right_ne_zero_of_mul h), map_mul, map_mul,
    div_mul_div_comm]

theorem Rep.div (a : Rep r f) (b : Rep r g) (nz : g r ≠ 0) :
    Rep r (fun x => f x / g x) := by
  obtain ⟨p,q,hq,hf⟩ := a
  obtain ⟨s,t,ht,hg⟩ := b
  have hs : ev r s ≠ 0 := by
    intro he
    exact nz (by rw [hg r ht, he, zero_div])
  refine ⟨p*t*t,q*s*t,by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero hq hs) ht,
    fun x h => ?_⟩
  simp only [map_mul] at h
  have ht' := right_ne_zero_of_mul h
  have hq' := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  dsimp only
  rw [hf x hq', hg x ht']
  simp only [map_mul,mul_div_mul_right _ _ ht']
  rw [div_eq_mul_inv, inv_div, div_mul_div_comm]

/-- A pair that agrees generically also agrees at every common regular input. -/
theorem Rep.compare (a : Rep r f) (b : Rep u g) :
    (f =ᶠ[gen n] g ∧ (r = u → f r = g u)) ∨ (∀ᶠ x in gen n, f x ≠ g x) := by
  obtain ⟨p,q,hq,hf⟩ := a
  obtain ⟨s,t,ht,hg⟩ := b
  have hn : q ≠ 0 := fun e => hq (by rw [e,map_zero])
  have hm : t ≠ 0 := fun e => ht (by rw [e,map_zero])
  have test (x : Row n) (h : ev x q ≠ 0) (k : ev x t ≠ 0) :
      f x = g x ↔ ev x (p*t-s*q) = 0 := by
    rw [hf x h, hg x k, div_eq_div_iff h k, map_sub, map_mul, map_mul, sub_eq_zero]
  by_cases he : p*t-s*q = 0
  · left
    constructor
    · filter_upwards [avoid hn, avoid hm] with x h k
      exact (test x h k).2 (by rw [he,map_zero])
    · rintro rfl
      exact (test r hq ht).2 (by rw [he,map_zero])
  · right
    filter_upwards [avoid hn, avoid hm, avoid he] with x h k e
    exact mt (test x h k).1 e

variable {s t : Finset (Fin n)} {a b : ℚ}

/-- An actual evaluation extended to generic inputs, retaining its exact support. -/
structure Realizes (r : Row n) (s : Finset (Fin n)) (a : ℚ) (f : Row n → ℚ) : Prop where
  frac : Rep r f
  here : f r = a
  valid : ∀ᶠ x in gen n, Evaluates x s (f x)
  used : s.Nonempty
  detects : ∀ i, ∀ᶠ x in gen n, f (bump i x) ≠ f x ↔ i ∈ s

theorem Realizes.nonzero (h : Realizes r s a f) : ∀ᶠ x in gen n, f x ≠ 0 := by
  rcases h.frac.compare (Rep.zero r) with ⟨he,_⟩ | hn
  · obtain ⟨i,hi⟩ := h.used
    have hz : ∀ᶠ x in gen n, f x = 0 := he
    obtain ⟨x,hx,hb,hd⟩ := (hz.and ((bump_gen i hz).and (h.detects i))).exists
    exact False.elim ((hd.mpr hi) (hb.trans hx.symm))
  · exact hn

theorem Realizes.separate (h : Realizes r s a f) (k : Realizes u t b g)
    (ne : s ≠ t ∨ (r = u ∧ a ≠ b)) : ∀ᶠ x in gen n, f x ≠ g x := by
  rcases h.frac.compare k.frac with ⟨he,h0⟩ | hn
  · exfalso
    rcases ne with hs | ⟨hr,hab⟩
    · apply hs
      ext i
      have eq : ∀ᶠ x in gen n, f x = g x := he
      obtain ⟨x,hx,hb,hf,hg⟩ :=
        (eq.and ((bump_gen i eq).and ((h.detects i).and (k.detects i)))).exists
      rw [← hf, ← hg, hb, hx]
    · exact hab (h.here.symm.trans ((h0 hr).trans k.here))
  · exact hn

theorem combine (op : ℚ → ℚ → ℚ) (hd : Disjoint s t)
    (h : Realizes r s a f) (k : Realizes r t b g)
    (frac : Rep r (fun x => op (f x) (g x)))
    (rule : ∀ {x : Row n} {v w : ℚ}, w ≠ 0 → Evaluates x s v → Evaluates x t w →
      Evaluates x (s ∪ t) (op v w))
    (cl : ∀ {v v' w}, w ≠ 0 → op v w = op v' w → v = v')
    (cr : ∀ {v w w'}, v ≠ 0 → op v w = op v w' → w = w') :
    Realizes r (s ∪ t) (op a b) (fun x => op (f x) (g x)) := by
  refine ⟨frac, by simp only [h.here, k.here], ?_, h.used.mono subset_union_left, ?_⟩
  · filter_upwards [h.valid, k.valid, k.nonzero] with x hf hg hn
    exact rule hn hf hg
  intro i
  filter_upwards [h.detects i, k.detects i, h.nonzero, k.nonzero] with x hf hg ha hb
  rw [mem_union]
  by_cases hi : i ∈ s
  · have e := not_ne_iff.mp (mt hg.mp (disjoint_left.mp hd hi))
    rw [e]
    exact iff_of_true (fun eq => hf.mpr hi (cl hb eq)) (Or.inl hi)
  have e := not_ne_iff.mp (mt hf.mp hi)
  rw [e, or_iff_right hi, ← hg]
  exact ⟨fun ne eq => ne (by rw [eq]), fun ne eq => ne (cr ha eq)⟩

theorem lift_eval (h : Evaluates r s a) : ∃ f, Realizes r s a f := by
  induction h with
  | input i =>
    refine ⟨fun x => (x i : ℚ), ⟨X i,1,by simp,fun x _ => by simp [ev]⟩, rfl,
      Eventually.of_forall (fun _ => Evaluates.input i), by simp, ?_⟩
    intro j
    apply Eventually.of_forall
    intro x
    by_cases hij : i = j
    · subst j
      simp [bump]
    · simp [bump,hij,Ne.symm hij]
  | add hd _ _ ih ik =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ik
    exact ⟨_, combine (· + ·) hd hf hg (hf.frac.add hg.frac) (fun _ => Evaluates.add hd)
      (fun _ => add_right_cancel) (fun _ => add_left_cancel)⟩
  | sub hd _ _ ih ik =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ik
    exact ⟨_, combine (· - ·) hd hf hg (hf.frac.sub hg.frac) (fun _ => Evaluates.sub hd)
      (fun _ => sub_left_inj.mp) (fun _ => sub_right_inj.mp)⟩
  | mul hd _ _ ih ik =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ik
    exact ⟨_, combine (· * ·) hd hf hg (hf.frac.mul hg.frac) (fun _ => Evaluates.mul hd)
      (fun hn => mul_right_cancel₀ hn) (fun hn => mul_left_cancel₀ hn)⟩
  | div hd hn _ _ ih ik =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ik
    refine ⟨_, combine (· / ·) hd hf hg (hf.frac.div hg.frac (by rw [hg.here]; exact hn))
      (fun nz => Evaluates.div hd nz) (fun nz => (div_left_inj' nz).mp) ?_⟩
    intro v w w' nz eq
    simp only [div_eq_mul_inv] at eq
    exact inv_injective (mul_left_cancel₀ nz eq)

/-- Outputs admitted by a family of supports. -/
def vals (r : Row n) (P : Finset (Fin n) → Prop) : Set ℚ :=
  {v | ∃ s, P s ∧ Evaluates r s v}

def allVals (r : Row n) : Set ℚ := {v | ∃ s, Evaluates r s v}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f75307e687faa56ae9d9f8912c96b043e773483d/reductions/oeis-a133568.R1.lean (via LTS Wiki)
-- Adapted from the finite closure bound in the parent reduction by @Air-crypto.
private def operate (i : Fin 4) (q : ℚ × ℚ) : ℚ :=
  match i.val with
  | 0 => q.1 + q.2
  | 1 => q.1 - q.2
  | 2 => q.1 * q.2
  | _ => q.1 / q.2

private def operations (s : Finset ℚ) : Finset ℚ :=
  ((univ : Finset (Fin 4)) ×ˢ (s ×ˢ s)).image fun p => operate p.1 p.2

private def outputs {n : ℕ} (row : Fin n → ℕ) : ℕ → Finset ℚ
  | 0 => univ.image fun i => (row i : ℚ)
  | k + 1 => outputs row k ∪ operations (outputs row k)

private theorem outputs_mono {n : ℕ} (row : Fin n → ℕ) :
    Monotone (outputs row) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private theorem outputs_combine {n : ℕ} {row : Fin n → ℕ}
    {s t : Finset (Fin n)} {x y : ℚ} (hd : Disjoint s t)
    (hx : 0 < s.card ∧ x ∈ outputs row s.card)
    (hy : 0 < t.card ∧ y ∈ outputs row t.card) (i : Fin 4) :
    0 < (s ∪ t).card ∧ operate i (x,y) ∈ outputs row (s ∪ t).card := by
  rw [card_union_of_disjoint hd]
  have hsp := hx.1
  have htp := hy.1
  refine ⟨by omega, ?_⟩
  let k := s.card + t.card - 1
  rw [show s.card + t.card = k + 1 by dsimp [k]; omega]
  apply mem_union_right
  refine mem_image.2 ⟨(i,(x,y)), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨?_, ?_⟩⟩, rfl⟩
  · exact outputs_mono row (by dsimp [k]; omega) hx.2
  · exact outputs_mono row (by dsimp [k]; omega) hy.2

private theorem mem_outputs {n : ℕ} {row : Fin n → ℕ} {s : Finset (Fin n)} {q : ℚ}
    (h : Evaluates row s q) : 0 < s.card ∧ q ∈ outputs row s.card := by
  induction h with
  | input i =>
    refine ⟨by simp, outputs_mono row (show 0 ≤ ({i} : Finset (Fin n)).card by omega) ?_⟩
    exact mem_image.2 ⟨i, mem_univ _, rfl⟩
  | add hd _ _ ia ib => exact outputs_combine hd ia ib 0
  | sub hd _ _ ia ib => exact outputs_combine hd ia ib 1
  | mul hd _ _ ia ib => exact outputs_combine hd ia ib 2
  | div hd _ _ _ ia ib => exact outputs_combine hd ia ib 3

theorem finite_all (r : Row n) : (allVals r).Finite := by
  apply (outputs r n).finite_toSet.subset
  rintro q ⟨s,hs⟩
  exact outputs_mono r (by simpa using card_le_univ s) (mem_outputs hs).2

theorem finite_vals (r : Row n) (P : Finset (Fin n) → Prop) : (vals r P).Finite :=
  (finite_all r).subset (fun _ ⟨s,_,h⟩ => ⟨s,h⟩)

/-- A finite family of evaluations from possibly different input rows
can be realized without collisions if each pair is already distinguished
by its support or by unequal values in one row. -/
theorem simultaneous {ι : Type} [Finite ι] (R : ι → Row n)
    (S : ι → Finset (Fin n)) (v : ι → ℚ) (P : Finset (Fin n) → Prop)
    (he : ∀ i, Evaluates (R i) (S i) (v i)) (hp : ∀ i, P (S i))
    (hd : ∀ i j, i ≠ j → S i ≠ S j ∨ (R i = R j ∧ v i ≠ v j)) :
    ∀ᶠ x in gen n, Nat.card ι ≤ (vals x P).ncard := by
  choose F hF using fun i => lift_eval (he i)
  have hv : ∀ᶠ x in gen n, ∀ i, Evaluates x (S i) (F i x) :=
    eventually_all.mpr fun i => (hF i).valid
  have hi : ∀ᶠ x in gen n, ∀ i j, i ≠ j → F i x ≠ F j x := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => False.elim (h' h)
    exact ((hF i).separate (hF j) (hd i j h)).mono fun _ hh _ => hh
  filter_upwards [hv,hi] with x hx hk
  let := (finite_vals x P).fintype
  let f' : ι → vals x P := fun i => ⟨F i x, S i, hp i, hx i⟩
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_le_card_of_injective f'
  intro i j hij
  exact Classical.byContradiction fun hn => hk i j hn (congrArg Subtype.val hij)

variable (P Q : Finset (Fin n) → Prop)

/-- Disjoint families of supports can simultaneously retain their
separate scores, even when the witnesses come from different rows. -/
theorem split_bound (r u : Row n) (sep : ∀ s, P s → Q s → False) :
    ∀ᶠ x in gen n, (vals r P).ncard + (vals u Q).ncard ≤
      (vals x (fun s => P s ∨ Q s)).ncard := by
  let := (finite_vals r P).fintype
  let := (finite_vals u Q).fintype
  choose A hA eA using fun i : vals r P => (show ∃ s, P s ∧ Evaluates r s i.val from i.property)
  choose B hB eB using fun i : vals u Q => (show ∃ s, Q s ∧ Evaluates u s i.val from i.property)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_sum]
  apply simultaneous (Sum.elim (fun _ => r) (fun _ => u)) (Sum.elim A B)
    (Sum.elim Subtype.val Subtype.val)
  · rintro (i|j)
    · exact eA i
    · exact eB j
  · rintro (i|j)
    · exact Or.inl (hA i)
    · exact Or.inr (hB j)
  · rintro (i|i) (j|j) h
    · exact Or.inr ⟨rfl,fun e => h (congrArg Sum.inl (Subtype.ext e))⟩
    · exact Or.inl (fun e => sep _ (hA i) ((show A i = B j from e).symm ▸ hB j))
    · exact Or.inl (fun e => sep _ (hA j) ((show B i = A j from e) ▸ hB i))
    · exact Or.inr ⟨rfl,fun e => h (congrArg Sum.inr (Subtype.ext e))⟩

theorem split_upper (r : Row n) :
    (vals r (fun s => P s ∨ Q s)).ncard ≤ (vals r P).ncard + (vals r Q).ncard := by
  refine le_trans (Set.ncard_le_ncard ?_ ((finite_vals r P).union (finite_vals r Q)))
    (Set.ncard_union_le _ _)
  rintro q ⟨s,hp,hs⟩
  exact hp.elim (fun h => Or.inl ⟨s,h,hs⟩) (fun h => Or.inr ⟨s,h,hs⟩)

def MaxScore (r : Row n) : Prop :=
  ∀ x : Row n, (∀ i, 0 < x i) → resultCount x ≤ resultCount r

theorem complementary (r : Row n) :
    (vals r (fun s => P s ∨ ¬ P s)).ncard = resultCount r := by
  have h : vals r (fun s => P s ∨ ¬ P s) = allVals r := by
    ext q
    exact ⟨fun ⟨s,_,e⟩ => ⟨s,e⟩,fun ⟨s,e⟩ => ⟨s,Classical.em _,e⟩⟩
  rw [h]
  rfl

/-- A restriction on the allowed supports cannot increase the loss
relative to any maximizing row. The order of the two test rows matters. -/
theorem deficit (r u v : Row n) (hr : MaxScore r) :
    (vals v P).ncard + resultCount u ≤ (vals u P).ncard + resultCount r := by
  let Q' := fun s => ¬ P s
  obtain ⟨x,hx,h⟩ := (positive.and (split_bound P Q' v u (fun _ a b => b a))).exists
  have k := split_upper P Q' u
  rw [complementary P x] at h
  rw [complementary P u] at k
  have := hr x hx
  omega

theorem maximal_family (hr : MaxScore r) (v : Row n) :
    (vals v P).ncard ≤ (vals r P).ncard := by
  have := deficit P r r v hr
  omega

/-- Sharp additivity at the optimum for disjoint families of supports. -/
theorem split_exact (hr : MaxScore r) (sep : ∀ s, P s → Q s → False) :
    (vals r (fun s => P s ∨ Q s)).ncard = (vals r P).ncard + (vals r Q).ncard := by
  obtain ⟨x,hx⟩ := (split_bound P Q r r sep).exists
  exact le_antisymm (split_upper P Q r) (hx.trans (maximal_family _ hr x))

variable (e : Fin m ↪ Fin n)

def inside (e : Fin m ↪ Fin n) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∃ j, e j = i

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/219922
-- Adapted to arbitrary embeddings, including the empty domain.
theorem push_eval {t : Finset (Fin m)} (h : Evaluates (r ∘ e) t a) :
    Evaluates r (t.map e) a := by
  induction h with
  | input i => simpa using Evaluates.input (values := r) (e i)
  | add hd _ _ ih jh => rw [map_union]; exact Evaluates.add ((disjoint_map e).2 hd) ih jh
  | sub hd _ _ ih jh => rw [map_union]; exact Evaluates.sub ((disjoint_map e).2 hd) ih jh
  | mul hd _ _ ih jh => rw [map_union]; exact Evaluates.mul ((disjoint_map e).2 hd) ih jh
  | div hd nz _ _ ih jh => rw [map_union]; exact Evaluates.div ((disjoint_map e).2 hd) nz ih jh

theorem pull_eval (h : Evaluates r s a) (hs : inside e s) :
    ∃ t, Evaluates (r ∘ e) t a ∧ t.map e = s := by
  induction h with
  | input i =>
    obtain ⟨j,rfl⟩ := hs i (mem_singleton_self i)
    exact ⟨{j}, Evaluates.input (values := r ∘ e) j, by simp⟩
  | add hd _ _ ih jh =>
    obtain ⟨s,ha,rfl⟩ := ih (fun i h => hs i (mem_union_left _ h))
    obtain ⟨t,hb,rfl⟩ := jh (fun i h => hs i (mem_union_right _ h))
    exact ⟨s ∪ t, Evaluates.add ((disjoint_map e).1 hd) ha hb, map_union _ _⟩
  | sub hd _ _ ih jh =>
    obtain ⟨s,ha,rfl⟩ := ih (fun i h => hs i (mem_union_left _ h))
    obtain ⟨t,hb,rfl⟩ := jh (fun i h => hs i (mem_union_right _ h))
    exact ⟨s ∪ t, Evaluates.sub ((disjoint_map e).1 hd) ha hb, map_union _ _⟩
  | mul hd _ _ ih jh =>
    obtain ⟨s,ha,rfl⟩ := ih (fun i h => hs i (mem_union_left _ h))
    obtain ⟨t,hb,rfl⟩ := jh (fun i h => hs i (mem_union_right _ h))
    exact ⟨s ∪ t, Evaluates.mul ((disjoint_map e).1 hd) ha hb, map_union _ _⟩
  | div hd nz _ _ ih jh =>
    obtain ⟨s,ha,rfl⟩ := ih (fun i h => hs i (mem_union_left _ h))
    obtain ⟨t,hb,rfl⟩ := jh (fun i h => hs i (mem_union_right _ h))
    exact ⟨s ∪ t, Evaluates.div ((disjoint_map e).1 hd) nz ha hb, map_union _ _⟩

theorem restrict_count (r : Row n) : (vals r (inside e)).ncard = resultCount (r ∘ e) := by
  have h : vals r (inside e) = allVals (r ∘ e) := by
    ext q
    constructor
    · rintro ⟨s,hs,he⟩
      obtain ⟨t,ht,_⟩ := pull_eval e he hs
      exact ⟨t,ht⟩
    · rintro ⟨t,ht⟩
      refine ⟨t.map e,?_,push_eval e ht⟩
      intro i hi
      obtain ⟨j,_,hj⟩ := mem_map.mp hi
      exact ⟨j,hj⟩
  rw [h]
  rfl

theorem restriction_deficit (hr : MaxScore r) (u : Row n) (v : Row m) :
    resultCount v + resultCount u ≤ resultCount (u ∘ e) + resultCount r := by
  let w := Function.extend e v (fun _ => 1)
  have h := deficit (inside e) r u w hr
  rw [restrict_count, restrict_count, show w ∘ e = v from Function.extend_comp e.injective v _] at h
  exact h

/-- No lexicographic assumption and no lower bound on the length. -/
theorem hereditary (hr : MaxScore r) (v : Row m) :
    resultCount v ≤ resultCount (r ∘ e) := by
  exact Nat.le_of_add_le_add_right (restriction_deficit e hr r v)

end RowRestriction

theorem OMA.solution : OMA.R_oeis_a133568_R1.H1 := by
  intro n _ s hs
  refine ⟨fun i => hs.1 i.castSucc, fun t _ => ?_⟩
  exact RowRestriction.hereditary Fin.castSuccEmb (r := s) (fun x hx => (hs.2 x hx).1) t
