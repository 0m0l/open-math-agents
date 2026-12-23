import OMAStatements.S_mo_116117
open OMA.S_mo_116117
open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal

namespace SemiBound

noncomputable def param : I := ⟨50001 / 100000, by constructor <;> norm_num⟩

noncomputable abbrev law := setBernoulli (Set.univ : Set Edge) param

noncomputable def p : ℝ≥0 := 50001 / 100000
noncomputable def q : ℝ≥0 := 49999 / 100000
noncomputable def t : ℝ≥0 := 1001 / 1000
noncomputable def c : ℝ≥0 := 9997 / 10000
noncomputable def rate : ℝ≥0 := 99999 / 100000

lemma p_param : toNNReal param = p := rfl

lemma q_param : toNNReal (σ param) = q := by
  ext
  change 1 - (50001 / 100000 : ℝ) = 49999 / 100000
  norm_num

noncomputable def coin (b : Bool) : ℝ≥0∞ := if b then ↑p else ↑q

def event (l : List (Edge × Bool)) : Set (Set Edge) :=
  {ω | ∀ e ∈ l, (e.1 ∈ ω ↔ e.2 = true)}

noncomputable def weight (l : List (Edge × Bool)) : ℝ≥0∞ :=
  (l.map fun e => coin e.2).prod

lemma event_append (l m : List (Edge × Bool)) : event (l ++ m) = event l ∩ event m := by
  ext ω
  simp only [event, Set.mem_setOf_eq, List.mem_append, Set.mem_inter_iff]
  aesop

lemma weight_append (l m : List (Edge × Bool)) :
    weight (l ++ m) = weight l * weight m := by simp [weight]

lemma cylinder (l : List (Edge × Bool)) (hl : (l.map Prod.fst).Nodup) :
    law (event l) = weight l := by
  classical
  let f : Fin l.length → Edge := fun i => (l.get i).1
  have hf : Function.Injective f := by
    intro i j hij
    let i' : Fin (l.map Prod.fst).length := ⟨i, by simpa using i.isLt⟩
    let j' : Fin (l.map Prod.fst).length := ⟨j, by simpa using j.isLt⟩
    have h : (l.map Prod.fst).get i' = (l.map Prod.fst).get j' := by
      simpa [i', j', List.get_eq_getElem, f] using hij
    exact Fin.ext (congrArg (fun z : Fin (l.map Prod.fst).length => z.val) ((List.nodup_iff_injective_get.mp hl) h))
  let s := Finset.univ.map (⟨f, hf⟩ : Fin l.length ↪ Edge)
  let v : Edge → Prop := fun e => ∃ i : Fin l.length, f i = e ∧ (l.get i).2 = true
  have hv (i : Fin l.length) : v (f i) ↔ (l.get i).2 = true := by
    constructor
    · rintro ⟨j, hj, hj'⟩
      rwa [← hf hj]
    · exact fun h => ⟨i, rfl, h⟩
  have he : (fun a : Edge → Prop => {e | a e}) ⁻¹' event l =
      (s : Set Edge).pi (fun e => {v e}) := by
    ext a
    change (∀ z ∈ l, a z.1 ↔ z.2 = true) ↔ _
    simp only [Set.mem_pi, Finset.mem_coe, s, Finset.mem_map, Finset.mem_univ, true_and,
      Set.mem_singleton_iff, Function.Embedding.coeFn_mk]
    constructor
    · rintro h _ ⟨i, rfl⟩
      exact propext ((h _ (List.get_mem _ _)).trans (hv i).symm)
    · intro h z hz
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
      have hh := h (f i) ⟨i, rfl⟩
      exact (Iff.of_eq hh).trans (hv i)
  unfold law
  rw [setBernoulli_apply', he, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Finset.prod_map]
  have hc (i : Fin l.length) :
      bernoulliMeasure (f i ∈ (Set.univ : Set Edge)) False param {v (f i)} =
        coin (l.get i).2 := by
    rw [bernoulliMeasure_apply _ (measurableSet_singleton _)]
    have hh : (l.get i).2 = l[i.val].2 := rfl
    cases h : l[i.val].2 with
    | false =>
      have h' : v (f i) = False := propext (by rw [hv, hh, h]; simp)
      simp [h', hh, h, coin, q_param]
    | true =>
      have h' : v (f i) = True := propext (by rw [hv, hh, h]; simp)
      simp [h', hh, h, coin, p_param]
  change (∏ i : Fin l.length, bernoulliMeasure (f i ∈ (Set.univ : Set Edge)) False param {v (f i)}) = _
  simp only [hc]
  rw [weight, ← List.prod_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (by simp [List.get_eq_getElem])

def scan (f : ℕ → Edge) (n : ℕ) (b : Bool) : List (Edge × Bool) :=
  ((List.range n).map fun i => (f i, !b)) ++ [(f n, b)]

lemma scan_mem {f : ℕ → Edge} {n : ℕ} {b : Bool} {e : Edge} :
    e ∈ (scan f n b).map Prod.fst ↔ ∃ i ≤ n, f i = e := by
  simp only [scan, List.map_append, List.map_map, List.map_cons, List.map_nil,
    List.mem_append, List.mem_map, List.mem_range, List.mem_singleton, Function.comp_apply]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨n, le_rfl, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rcases lt_or_eq_of_le hi with h | rfl
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr rfl

lemma scan_nodup {f : ℕ → Edge} (hf : Function.Injective f) (n : ℕ) (b : Bool) :
    ((scan f n b).map Prod.fst).Nodup := by
  simp only [scan, List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine List.nodup_append.mpr ⟨List.nodup_range.map hf, by simp, ?_⟩
  simp only [List.mem_map, List.mem_range, Function.comp_apply, List.mem_singleton]
  rintro _ ⟨i, hi, rfl⟩ _ rfl he
  exact (Nat.ne_of_lt hi) (hf he)

lemma scan_weight (f : ℕ → Edge) (n : ℕ) (b : Bool) :
    weight (scan f n b) = coin (!b) ^ n * coin b := by
  simp [scan, weight, List.map_map, Function.comp_def, List.map_const']

lemma scan_result {f : ℕ → Edge} {n : ℕ} {b : Bool} {ω : Set Edge}
    (h : ω ∈ event (scan f n b)) : (f n ∈ ω ↔ b = true) :=
  h (f n, b) (by simp [scan])

lemma scan_before {f : ℕ → Edge} {n i : ℕ} {b : Bool} {ω : Set Edge}
    (h : ω ∈ event (scan f n b)) (hi : i < n) :
    (f i ∈ ω ↔ (!b) = true) :=
  h _ (by simp [scan, List.mem_map, List.mem_range, hi]; exact Or.inl ⟨i, hi, rfl⟩)

def X (d : Bool) (x : ℤ) : ℤ := if d then -x else x

lemma XX (d : Bool) (x : ℤ) : X d (X d x) = x := by cases d <;> simp [X]

def V (d : Bool) (y x : ℤ) : Edge := ((X d x, y), true)
def H (d : Bool) (y x : ℤ) : Edge := ((if d then -x-1 else x, y), false)

lemma V_inj (d : Bool) (y : ℤ) : Function.Injective (V d y) := by
  intro x z h
  have he := congrArg (fun e : Edge => e.1.1) h
  change X d x = X d z at he
  simpa only [XX] using congrArg (X d) he

lemma H_inj (d : Bool) (y : ℤ) : Function.Injective (H d y) := by
  intro x z h
  have he := congrArg (fun e : Edge => e.1.1) h
  cases d <;> simp [H] at he <;> omega

lemma step_cases {ω : Set Edge} {d : Bool} {x z y w : ℤ}
    (h : Step ω (X d x, y) (X d z, w)) :
    (z = x+1 ∧ w = y ∧ H d y x ∈ ω) ∨
    (z = x-1 ∧ w = y ∧ H d y z ∈ ω) ∨
    (z = x ∧ w = y+1 ∧ V d y x ∈ ω) := by
  cases d <;> simp [Step, X, H, V, Prod.mk_add_mk, Prod.mk.injEq] at h ⊢
  · rcases h with (⟨⟨a,b⟩,e⟩ | ⟨⟨a,b⟩,e⟩ | ⟨⟨a,b⟩,e⟩)
    · exact Or.inl ⟨a,b,e⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, by rwa [b]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, e⟩)
  · rcases h with (⟨⟨a,b⟩,e⟩ | ⟨⟨a,b⟩,e⟩ | ⟨⟨a,b⟩,e⟩)
    · have h' : -z-1 = -x := by omega
      exact Or.inr (Or.inl ⟨by omega, by omega, by rwa [h']⟩)
    · have h' : -x-1 = -z := by omega
      exact Or.inl ⟨by omega, by omega, by rwa [h', b]⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega, e⟩)

def offset (h : Bool) (a : ℕ) : ℤ := (a : ℤ) + if h && (a != 0) then 1 else 0

lemma offset_strict (h : Bool) : StrictMono (offset h) := by
  intro i j hij
  cases h <;> simp [offset]
  · omega
  · have hj : j ≠ 0 := by omega
    by_cases hi : i = 0 <;> simp [hi, hj] <;> omega

def inside (r : ℤ) (h : Bool) (x : ℤ) : Prop :=
  x ≤ r ∧ (h = true → x ≠ r-1)

lemma offset_repr {r x : ℤ} {h : Bool} (hx : inside r h x) :
    ∃ a : ℕ, x = r - offset h a := by
  rcases hx with ⟨hx, hx'⟩
  cases h
  · refine ⟨(r-x).toNat, ?_⟩
    simp [offset]
    omega
  · by_cases hr : x = r
    · exact ⟨0, by simpa [offset] using hr⟩
    · have hne := hx' rfl
      have ha : (r-x-1).toNat ≠ 0 := by omega
      refine ⟨(r-x-1).toNat, ?_⟩
      simp [offset, ha]
      omega

abbrev Bits := Bool × Bool × Bool
abbrev Outcome := ℕ × ℕ × Bits
abbrev State := ℤ × Bool

def src (s : State) (a : ℕ) : ℤ := s.1 - offset s.2 a

def after (s : State) (o : Outcome) : State :=
  (src s o.1 + o.2.1, (o.2.1 == 0) && !o.2.2.1 && !o.2.2.2.1 && !o.2.2.2.2)

def vray (d : Bool) (y : ℤ) (s : State) (i : ℕ) : Edge := V d y (src s i)
def hray (d : Bool) (y x : ℤ) (i : ℕ) : Edge := H d y (x+i)

lemma src_strict (s : State) : StrictAnti (src s) := by
  intro i j hij
  have := offset_strict s.2 hij
  unfold src
  omega

lemma vray_inj (d : Bool) (y : ℤ) (s : State) : Function.Injective (vray d y s) :=
  (V_inj d y).comp (src_strict s).injective

lemma hray_inj (d : Bool) (y x : ℤ) : Function.Injective (hray d y x) :=
  (H_inj d y).comp (by intro i j hij; change x + (i : ℤ) = x + (j : ℤ) at hij; omega)

def tests (d : Bool) (y z : ℤ) (j : Bits) : List (Edge × Bool) :=
  [(V d y (z-1), j.1), (H d (y+1) (z-1), j.2.1), (H d (y+1) (z-2), j.2.2)]

def row (d : Bool) (y : ℤ) (s : State) (o : Outcome) : List (Edge × Bool) :=
  scan (vray d y s) o.1 true ++
  scan (hray d (y+1) (src s o.1)) o.2.1 false ++
  tests d y (src s o.1) o.2.2

lemma row_nodup (d : Bool) (y : ℤ) (s : State) (o : Outcome) :
    ((row d y s o).map Prod.fst).Nodup := by
  simp only [row, List.map_append]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨scan_nodup (vray_inj d y s) _ _, scan_nodup (hray_inj d (y+1) _) _ _, ?_⟩,
    ?_, ?_⟩
  · intro e he f hf
    obtain ⟨i, _, rfl⟩ := scan_mem.mp he
    obtain ⟨j, _, rfl⟩ := scan_mem.mp hf
    intro h
    have := congrArg Prod.snd h
    simp [vray, hray, V, H] at this
  · simp [tests, V, H]
    cases d <;> simp <;> omega
  · intro e he f hf
    simp only [tests, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i, hi, rfl⟩ := scan_mem.mp he
      rcases hf with rfl | rfl | rfl
      · intro h
        have h' := V_inj d y h
        have hm := (src_strict s).antitone hi
        omega
      · intro h
        have := congrArg Prod.snd h
        simp [vray, V, H] at this
      · intro h
        have := congrArg Prod.snd h
        simp [vray, V, H] at this
    · obtain ⟨i, hi, rfl⟩ := scan_mem.mp he
      rcases hf with rfl | rfl | rfl
      · intro h
        have := congrArg Prod.snd h
        simp [hray, V, H] at this
      · intro h
        have h' := H_inj d (y+1) h
        omega
      · intro h
        have h' := H_inj d (y+1) h
        omega

lemma row_levels {d : Bool} {y : ℤ} {s : State} {o : Outcome} {e : Edge}
    (he : e ∈ (row d y s o).map Prod.fst) :
    (e.2 = true ∧ e.1.2 = y) ∨ (e.2 = false ∧ e.1.2 = y+1) := by
  simp only [row, List.map_append, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨i, hi, rfl⟩ := scan_mem.mp he
    exact Or.inl ⟨rfl,rfl⟩
  · obtain ⟨i, hi, rfl⟩ := scan_mem.mp he
    exact Or.inr ⟨rfl,rfl⟩
  · simp only [tests, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

noncomputable def prob (o : Outcome) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) ^ o.1 * ↑p) * ((p : ℝ≥0∞) ^ o.2.1 * ↑q) *
    (coin o.2.2.1 * coin o.2.2.2.1 * coin o.2.2.2.2)

lemma row_weight (d : Bool) (y : ℤ) (s : State) (o : Outcome) :
    weight (row d y s o) = prob o := by
  rw [row, weight_append, weight_append, scan_weight, scan_weight]
  simp [tests, weight, coin, prob, mul_assoc]

lemma row_bounds {d : Bool} {y : ℤ} {s : State} {o : Outcome} {ω : Set Edge}
    (he : ω ∈ event (row d y s o)) :
    H d (y+1) (after s o).1 ∉ ω ∧
    (∀ x, inside s.1 s.2 x → V d y x ∈ ω → inside (after s o).1 (after s o).2 x) ∧
    ((after s o).2 = true →
      H d (y+1) ((after s o).1-1) ∉ ω ∧ H d (y+1) ((after s o).1-2) ∉ ω) := by
  simp only [row, event_append, Set.mem_inter_iff] at he
  obtain ⟨⟨hv, hh⟩, ht⟩ := he
  have hstop := scan_result hh
  have ht1 := ht (V d y (src s o.1-1), o.2.2.1) (by simp [tests])
  have ht2 := ht (H d (y+1) (src s o.1-1), o.2.2.2.1) (by simp [tests])
  have ht3 := ht (H d (y+1) (src s o.1-2), o.2.2.2.2) (by simp [tests])
  have hflag (h : (after s o).2 = true) :
      o.2.1 = 0 ∧ o.2.2.1 = false ∧ o.2.2.2.1 = false ∧ o.2.2.2.2 = false := by
    simpa [after, Bool.and_eq_true, and_assoc] using h
  refine ⟨by simpa [after, hray] using hstop, ?_, ?_⟩
  · intro x hx hV
    obtain ⟨i, rfl⟩ := offset_repr hx
    change V d y (src s i) ∈ ω at hV
    have hi : o.1 ≤ i := by
      by_contra! h
      simpa [vray, hV] using scan_before hv h
    have hle := (src_strict s).antitone hi
    refine ⟨by change src s i ≤ src s o.1 + _; omega, ?_⟩
    intro hf
    obtain ⟨hb,hj,_,_⟩ := hflag hf
    intro heq
    change src s i = src s o.1 + (o.2.1 : ℤ)-1 at heq
    rw [hb, Nat.cast_zero, add_zero] at heq
    simpa [hj, ← heq, hV] using ht1
  · intro hf
    obtain ⟨hb,_,hj,hk⟩ := hflag hf
    simpa [after, hb, hj, hk] using And.intro ht2 ht3

lemma inside_step {ω : Set Edge} {d : Bool} {y x z : ℤ} {s : State}
    (hl : H d y s.1 ∉ ω)
    (hh : s.2 = true → H d y (s.1-1) ∉ ω ∧ H d y (s.1-2) ∉ ω)
    (hi : inside s.1 s.2 x)
    (hs : (z = x+1 ∧ H d y x ∈ ω) ∨ (z = x-1 ∧ H d y z ∈ ω)) :
    inside s.1 s.2 z := by
  obtain ⟨hle, hne⟩ := hi
  rcases hs with ⟨hz, he⟩ | ⟨hz, he⟩
  · refine ⟨?_, ?_⟩
    · by_contra! hn
      have : x = s.1 := by omega
      exact hl (this ▸ he)
    · intro hf hz'
      have : x = s.1-2 := by omega
      exact (hh hf).2 (this ▸ he)
  · refine ⟨by omega, ?_⟩
    intro hf hz'
    exact (hh hf).1 (hz' ▸ he)


noncomputable def discount (h : Bool) : ℝ≥0 := if h then c else 1

noncomputable def phi (s : State) : ℝ≥0∞ :=
  (↑t : ℝ≥0∞) ^ s.1 * ↑(discount s.2)

noncomputable def va (h : Bool) (a : ℕ) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) * (↑t)⁻¹)^a * ↑p *
    (if h && (a != 0) then (↑t : ℝ≥0∞)⁻¹ else 1)

noncomputable def vb (b : ℕ) (j : Bits) : ℝ≥0∞ :=
  ((p : ℝ≥0∞) * ↑t)^b * ↑q *
    (coin j.1 * coin j.2.1 * coin j.2.2 * ↑(discount
      ((b == 0) && !j.1 && !j.2.1 && !j.2.2)))

lemma t_nonzero : (t : ℝ≥0∞) ≠ 0 := by
  rw [ENNReal.coe_ne_zero]
  norm_num [t]

lemma t_one : (1 : ℝ≥0∞) ≤ ↑t := by
  exact_mod_cast (show (1 : ℝ≥0) ≤ t by apply NNReal.coe_le_coe.mp; norm_num [t])

lemma step_moment (s : State) (o : Outcome) :
    prob o * phi (after s o) = (↑t : ℝ≥0∞)^s.1 * (va s.2 o.1 * vb o.2.1 o.2.2) := by
  let T : ℝ≥0∞ := ↑t
  have ht := t_nonzero
  have htop : (t : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  unfold prob phi va vb
  simp only [after, src, offset, sub_eq_add_neg, neg_add_rev]
  rw [ENNReal.zpow_add ht htop, ENNReal.zpow_add ht htop,
    ENNReal.zpow_add ht htop, ENNReal.zpow_neg _ (↑o.1 : ℤ)]
  cases h : (s.2 && (o.1 != 0)) <;>
    simp only [zpow_natCast, mul_pow, ENNReal.zpow_neg, ENNReal.inv_pow, zpow_zero,
      zpow_one, inv_one, one_mul, mul_one, Bool.false_eq_true, if_true, if_false] <;> ring

noncomputable def mix : ℝ≥0 :=
  p^3 + 3*p^2*q + 3*p*q^2 + q^3*c

lemma bits_sum (b : ℕ) :
    (∑' j : Bits, vb b j) =
      ((p : ℝ≥0∞) * ↑t)^b * ↑q * (if b = 0 then ↑mix else 1) := by
  simp only [vb, ENNReal.tsum_mul_left]
  congr 1
  simp only [ tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hb : b = 0
  · subst b
    simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.true_and, beq_self_eq_true, pow_zero, true_and,
      if_true, discount, coin, ENNReal.coe_one, mul_one, one_mul, Bool.false_eq_true, eq_self,
      if_false, mix, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
    ring
  · have hh : (b == 0) = false := by simpa using hb
    simp only [hh, hb, if_false, coin, discount, Bool.false_and, Bool.true_eq_false, Bool.false_eq_true, eq_self, if_true,
      ENNReal.coe_one, mul_one]
    have hpq : (p : ℝ≥0∞) + ↑q = 1 := by
      exact_mod_cast (show p + q = 1 by norm_num [p,q])
    calc
      _ = ((p : ℝ≥0∞) + ↑q)^3 := by ring
      _ = _ := by simp [hpq]

noncomputable def ar : ℝ≥0 := q * t⁻¹
noncomputable def br : ℝ≥0 := p * t

lemma ar_lt : ar < 1 := by norm_num [ar, q, t]
lemma br_lt : br < 1 := by norm_num [br, p, t]

lemma ar_coe : (ar : ℝ≥0∞) = ↑q * (↑t)⁻¹ := by
  simp [ar, ENNReal.coe_inv, show t ≠ 0 by norm_num [t]]

lemma br_coe : (br : ℝ≥0∞) = ↑p * ↑t := by simp [br]

noncomputable def am (h : Bool) : ℝ≥0 :=
  p + ar * p * (if h then t⁻¹ else 1) * (1 - ar)⁻¹

noncomputable def bm : ℝ≥0 :=
  q * mix + br * q * (1-br)⁻¹

lemma va_sum (h : Bool) : (∑' a : ℕ, va h a) = ↑(am h) := by
  rw [tsum_eq_zero_add' (f := va h) ENNReal.summable]
  have he (n : ℕ) : va h (n+1) =
      (ar : ℝ≥0∞)^n * (↑ar * ↑p * ↑(if h then t⁻¹ else 1 : ℝ≥0)) := by
    simp only [va, ← ar_coe, Nat.add_one_ne_zero, bne_iff_ne, ne_eq, not_false_eq_true,
      Bool.and_true, pow_succ]
    cases h <;> simp [ENNReal.coe_inv, show t ≠ 0 by norm_num [t]] <;> ac_rfl
  simp only [he, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_inv (ne_of_gt (tsub_pos_of_lt ar_lt))]
  simp only [am, ENNReal.coe_add, ENNReal.coe_mul]
  have hzero : va h 0 = ↑p := by simp [va]
  rw [hzero]
  ac_rfl

lemma split_sum (f : ℕ → ℝ≥0∞) : (∑' n, f n) = f 0 + ∑' n, f (n+1) :=
  tsum_eq_zero_add' (f := f) ENNReal.summable

lemma vb_sum : (∑' b : ℕ, ∑' j : Bits, vb b j) = ↑bm := by
  simp only [bits_sum, ← br_coe]
  conv_lhs => rw [split_sum]
  simp only [Nat.add_one_ne_zero, if_false, if_true, pow_zero, one_mul, mul_one, pow_succ]
  simp_rw [mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_inv (ne_of_gt (tsub_pos_of_lt br_lt))]
  simp only [bm, ENNReal.coe_add, ENNReal.coe_mul]
  ac_rfl

lemma moment_num (h : Bool) : am h * bm ≤ rate * discount h := by
  have har : (↑(1-ar) : ℝ) = 1 - (ar : ℝ) :=
    NNReal.coe_sub (le_of_lt ar_lt)
  have hbr : (↑(1-br) : ℝ) = 1 - (br : ℝ) :=
    NNReal.coe_sub (le_of_lt br_lt)
  apply NNReal.coe_le_coe.mp
  cases h <;>
    simp only [am, bm, discount, Bool.false_eq_true, if_false, if_true,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, har, hbr, NNReal.coe_one] <;>
    norm_num [ar, br, p, q, t, c, rate, mix]

lemma moment (s : State) :
    (∑' o : Outcome, prob o * phi (after s o)) ≤ ↑rate * phi s := by
  simp only [step_moment, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_prod (f := fun a (bj : ℕ × Bits) => va s.2 a * vb bj.1 bj.2)]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod (f := vb), vb_sum,
    ENNReal.tsum_mul_right, va_sum]
  have hn : (↑(am s.2) : ℝ≥0∞) * ↑bm ≤ ↑rate * ↑(discount s.2) := by
    exact_mod_cast moment_num s.2
  calc
    _ ≤ (↑t : ℝ≥0∞)^s.1 * (↑rate * ↑(discount s.2)) := by gcongr
    _ = _ := by unfold phi; ac_rfl

lemma c_le_phi {s : State} (h : 0 ≤ s.1) : (c : ℝ≥0∞) ≤ phi s := by
  have h1 : (1 : ℝ≥0∞) ≤ (↑t : ℝ≥0∞)^s.1 := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [hn, zpow_natCast]
    exact one_le_pow₀ t_one
  have hc : (c : ℝ≥0∞) ≤ ↑(discount s.2) := by
    apply ENNReal.coe_le_coe.mpr
    cases s.2 <;> apply NNReal.coe_le_coe.mp <;> norm_num [discount, c]
  simpa only [one_mul, phi] using mul_le_mul' h1 hc


def Paths : ℕ → Type
  | 0 => Unit
  | n+1 => Outcome × Paths n

instance (n : ℕ) : Countable (Paths n) := by
  induction n with
  | zero => change Countable Unit; infer_instance
  | succ n ih =>
    letI : Countable (Paths n) := ih
    change Countable (Outcome × Paths n)
    infer_instance

def endpoint : (n : ℕ) → State → Paths n → State
  | 0, s, _ => s
  | n+1, s, (o, w) => endpoint n (after s o) w

def trail (d : Bool) : (n : ℕ) → ℤ → State → Paths n → List (Edge × Bool)
  | 0, _, _, _ => []
  | n+1, y, s, (o,w) => row d y s o ++ trail d n (y+1) (after s o) w

noncomputable def mass : (n : ℕ) → Paths n → ℝ≥0∞
  | 0, _ => 1
  | n+1, (o,w) => prob o * mass n w

lemma trail_nodup (d : Bool) (n : ℕ) (y : ℤ) (s : State) (w : Paths n) :
    ((trail d n y s w).map Prod.fst).Nodup ∧
    ∀ e ∈ (trail d n y s w).map Prod.fst,
      (e.2 = true ∧ y ≤ e.1.2) ∨ (e.2 = false ∧ y+1 ≤ e.1.2) := by
  induction n generalizing y s with
  | zero => simp [trail]
  | succ n ih =>
    change Outcome × Paths n at w
    obtain ⟨o,w⟩ := w
    obtain ⟨hn, hl⟩ := ih (y+1) (after s o) w
    simp only [trail, List.map_append]
    refine ⟨List.nodup_append.mpr ⟨row_nodup d y s o, hn, ?_⟩, ?_⟩
    · intro e he f hf h
      subst f
      rcases row_levels he with ⟨hb, hy⟩ | ⟨hb,hy⟩ <;>
        rcases hl e hf with ⟨hb', hy'⟩ | ⟨hb',hy'⟩ <;>
        first | simp_all | omega
    · intro e he
      rcases List.mem_append.mp he with he | he
      · rcases row_levels he with ⟨hb,hy⟩ | ⟨hb,hy⟩
        · exact Or.inl ⟨hb, le_of_eq hy.symm⟩
        · exact Or.inr ⟨hb, le_of_eq hy.symm⟩
      · rcases hl e he with ⟨hb,hy⟩ | ⟨hb,hy⟩
        · exact Or.inl ⟨hb, by omega⟩
        · exact Or.inr ⟨hb, by omega⟩

lemma trail_mass (d : Bool) (n : ℕ) (y : ℤ) (s : State) (w : Paths n) :
    law (event (trail d n y s w)) = mass n w := by
  rw [cylinder _ (trail_nodup d n y s w).1]
  induction n generalizing y s with
  | zero => simp [trail, weight, mass]
  | succ n ih =>
    change Outcome × Paths n at w
    obtain ⟨o,w⟩ := w
    simp only [trail, weight_append, row_weight, ih, mass]

lemma paths_moment (n : ℕ) (s : State) :
    (∑' w : Paths n, mass n w * phi (endpoint n s w)) ≤ (↑rate : ℝ≥0∞)^n * phi s := by
  induction n generalizing s with
  | zero => change (∑' _ : Unit, (1 : ℝ≥0∞) * phi s) ≤ _; simp
  | succ n ih =>
    change (∑' w : Outcome × Paths n, prob w.1 * mass n w.2 *
      phi (endpoint n (after s w.1) w.2)) ≤ _
    rw [ENNReal.tsum_prod (f := fun o w => prob o * mass n w * phi (endpoint n (after s o) w))]
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' o : Outcome, prob o * ((↑rate : ℝ≥0∞)^n * phi (after s o)) :=
        ENNReal.tsum_le_tsum (fun o => mul_le_mul' le_rfl (ih _))
      _ = (↑rate : ℝ≥0∞)^n * ∑' o : Outcome, prob o * phi (after s o) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext o
        ac_rfl
      _ ≤ _ := by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul' le_rfl (moment s)

def exceed (d : Bool) (n : ℕ) (s : State) : Set (Set Edge) :=
  ⋃ w : Paths n, if 0 ≤ (endpoint n s w).1 then event (trail d n 0 s w) else ∅

lemma exceed_le (d : Bool) (n : ℕ) (s : State) :
    law (exceed d n s) ≤ (↑c : ℝ≥0∞)⁻¹ * ((↑rate : ℝ≥0∞)^n * phi s) := by
  unfold exceed
  apply (measure_iUnion_le _).trans
  refine (ENNReal.tsum_le_tsum (g := fun w : Paths n => (↑c : ℝ≥0∞)⁻¹ * (mass n w * phi (endpoint n s w))) (fun w => ?_)).trans ?_
  · show law (if 0 ≤ (endpoint n s w).1 then event (trail d n 0 s w) else ∅) ≤
        (↑c : ℝ≥0∞)⁻¹ * (mass n w * phi (endpoint n s w))
    split_ifs with h
    · rw [trail_mass]
      have hc : (c : ℝ≥0∞) ≠ 0 := by rw [ENNReal.coe_ne_zero]; norm_num [c]
      calc
        mass n w = (↑c : ℝ≥0∞)⁻¹ * (mass n w * ↑c) := by
          rw [mul_comm (mass n w), ← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.coe_ne_top, one_mul]
        _ ≤ _ := by gcongr; exact c_le_phi h
    · simp
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (paths_moment n s)


lemma rate_lt : (rate : ℝ≥0∞) < 1 := by
  exact_mod_cast (show rate < 1 by norm_num [rate])

lemma coin_lt (b : Bool) : coin b < 1 := by
  cases b
  · change (q : ℝ≥0∞) < 1
    exact_mod_cast (show q < 1 by norm_num [q])
  · change (p : ℝ≥0∞) < 1
    exact_mod_cast (show p < 1 by norm_num [p])

lemma null_ray (f : ℕ → Edge) (hf : Function.Injective f) (b : Bool) :
    law {ω | ¬ ∃ i, (f i ∈ ω ↔ b = true)} = 0 := by
  let l : ℕ → List (Edge × Bool) := fun n => (List.range n).map fun i => (f i,!b)
  have he (n : ℕ) : law (event (l n)) = coin (!b)^n := by
    rw [cylinder]
    · simp [l, weight, List.map_map, Function.comp_def, List.map_const']
    · simpa only [l, List.map_map, Function.comp_def] using List.nodup_range.map hf
  have hb (n : ℕ) : law {ω | ¬ ∃ i, (f i ∈ ω ↔ b = true)} ≤ coin (!b)^n := by
    rw [← he]
    apply measure_mono
    intro ω hw z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    have H := fun h => hw ⟨i, h⟩
    cases b <;> simp_all
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (coin_lt _)) hb) bot_le

def good (ω : Set Edge) : Prop :=
  (∀ (d : Bool) (y : ℤ) (s : State), ∃ i, vray d y s i ∈ ω) ∧
  (∀ (d : Bool) (y x : ℤ), ∃ i, hray d y x i ∉ ω)

lemma bad_null : law {ω | ¬ good ω} = 0 := by
  classical
  let A (z : Bool × ℤ × State) := {ω : Set Edge | ¬ ∃ i, vray z.1 z.2.1 z.2.2 i ∈ ω}
  let B (z : Bool × ℤ × ℤ) := {ω : Set Edge | ¬ ∃ i, hray z.1 z.2.1 z.2.2 i ∉ ω}
  have ha (z) : law (A z) = 0 := by
    simpa [A] using null_ray (vray z.1 z.2.1 z.2.2) (vray_inj _ _ _) true
  have hb (z) : law (B z) = 0 := by
    simpa [B] using null_ray (hray z.1 z.2.1 z.2.2) (hray_inj _ _ _) false
  have he : {ω : Set Edge | ¬ good ω} ⊆ (⋃ z, A z) ∪ (⋃ z, B z) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, good, not_and_or, not_forall] at hω
    rcases hω with ⟨d,y,s,h⟩ | ⟨d,y,x,h⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨(d,y,s), h⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨(d,y,x), h⟩)
  apply le_antisymm _ bot_le
  calc
    _ ≤ law ((⋃ z, A z) ∪ (⋃ z, B z)) := measure_mono he
    _ ≤ law (⋃ z, A z) + law (⋃ z, B z) := measure_union_le _ _
    _ ≤ 0 := by
      have ha' := measure_iUnion_le (μ := law) A
      have hb' := measure_iUnion_le (μ := law) B
      simp only [ha, hb, tsum_zero] at ha' hb'
      simpa using add_le_add ha' hb'

lemma scan_first {ω : Set Edge} {f : ℕ → Edge} {b : Bool}
    [DecidablePred (fun n => f n ∈ ω ↔ b = true)]
    (h : ∃ n, (f n ∈ ω ↔ b = true)) :
    ω ∈ event (scan f (Nat.find h) b) := by
  intro z hz
  simp only [scan, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hz
  rcases hz with ⟨i, hi, rfl⟩ | rfl
  · have hn := Nat.find_min h hi
    cases b <;> simp_all
  · exact Nat.find_spec h

lemma good_row {ω : Set Edge} (hg : good ω) (d : Bool) (y : ℤ) (s : State) :
    ∃ o, ω ∈ event (row d y s o) := by
  classical
  have ha : ∃ n, (vray d y s n ∈ ω ↔ true = true) := by simpa using hg.1 d y s
  let a := Nat.find ha
  have hb : ∃ n, (hray d (y+1) (src s a) n ∈ ω ↔ false = true) := by
    simpa using hg.2 d (y+1) (src s a)
  let b := Nat.find hb
  let bit (e : Edge) : Bool := if e ∈ ω then true else false
  have hbit (e : Edge) : (e ∈ ω ↔ bit e = true) := by by_cases h : e ∈ ω <;> simp [bit,h]
  let j : Bits :=
    (bit (V d y (src s a-1)), bit (H d (y+1) (src s a-1)), bit (H d (y+1) (src s a-2)))
  refine ⟨(a,b,j), ?_⟩
  simp only [row, event_append, Set.mem_inter_iff]
  refine ⟨⟨scan_first ha, scan_first hb⟩, ?_⟩
  intro z hz
  simp only [tests, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl <;> exact hbit _

noncomputable def evolve {ω : Set Edge} (hg : good ω) (d : Bool) (s : State) : ℕ → State
  | 0 => s
  | n+1 => after (evolve hg d s n)
      (Classical.choose (good_row hg d n (evolve hg d s n)))

lemma evolve_bound {ω : Set Edge} (hg : good ω) (d : Bool) (r : ℤ)
    (hr : 0 ≤ r) (hc : H d 0 r ∉ ω) {w : ℤ × ℤ} (hw : w ∈ cluster ω) :
    ∃ n : ℕ, w.2 = n ∧ inside (evolve hg d (r,false) n).1
      (evolve hg d (r,false) n).2 (X d w.1) := by
  let S := evolve hg d (r,false)
  have row_spec (n : ℕ) :=
    row_bounds (Classical.choose_spec (good_row hg d n (S n)))
  have horiz (n : ℕ) : H d n (S n).1 ∉ ω ∧
      ((S n).2 = true → H d n ((S n).1-1) ∉ ω ∧ H d n ((S n).1-2) ∉ ω) := by
    cases n with
    | zero => exact ⟨hc, by simp [S, evolve]⟩
    | succ n =>
      have h := row_spec n
      simpa only [Nat.cast_succ, S, evolve] using And.intro h.1 h.2.2
  change Relation.ReflTransGen (Step ω) (0,0) w at hw
  induction hw with
  | refl => exact ⟨0, rfl, by simpa [S, evolve, inside, X] using hr⟩
  | @tail u v _ hs ih =>
    obtain ⟨n, hy, hx⟩ := ih
    have hs' : Step ω (X d (X d u.1), u.2) (X d (X d v.1), v.2) := by simpa only [XX, Prod.eta] using hs
    rcases step_cases hs' with ⟨h,hy',he⟩ | ⟨h,hy',he⟩ | ⟨h,hy',he⟩
    · have hhor := horiz n
      rw [← hy] at hhor
      exact ⟨n, hy'.trans hy, inside_step hhor.1 hhor.2 hx (Or.inl ⟨h,he⟩)⟩
    · have hhor := horiz n
      rw [← hy] at hhor
      exact ⟨n, hy'.trans hy, inside_step hhor.1 hhor.2 hx (Or.inr ⟨h,he⟩)⟩
    · refine ⟨n+1, by rw [Nat.cast_succ, hy', hy], ?_⟩
      rw [h]
      have he' : V d n (X d u.1) ∈ ω := by simpa only [hy] using he
      exact (row_spec n).2.1 _ hx he'

lemma evolve_prefix {ω : Set Edge} (hg : good ω) (d : Bool) (s : State)
    (n k : ℕ) :
    ∃ w : Paths n, ω ∈ event (trail d n k (evolve hg d s k) w) ∧
      endpoint n (evolve hg d s k) w = evolve hg d s (k+n) := by
  induction n generalizing k with
  | zero => exact ⟨(), by simp [trail, event], rfl⟩
  | succ n ih =>
    obtain ⟨w, hw, he⟩ := ih (k+1)
    let o := Classical.choose (good_row hg d k (evolve hg d s k))
    refine ⟨(o,w), ?_, ?_⟩
    · simp only [trail, event_append, Set.mem_inter_iff]
      exact ⟨Classical.choose_spec (good_row hg d k (evolve hg d s k)),
        by simpa only [Nat.cast_succ, evolve] using hw⟩
    · rw [show k+(n+1) = k+1+n by omega]
      exact he

lemma evolve_exceed {ω : Set Edge} (hg : good ω) (d : Bool) (s : State) (n : ℕ)
    (h : 0 ≤ (evolve hg d s n).1) : ω ∈ exceed d n s := by
  obtain ⟨w, hw, he⟩ := evolve_prefix hg d s n 0
  refine Set.mem_iUnion.mpr ⟨w, ?_⟩
  simp only [Nat.cast_zero, evolve, Nat.zero_add] at hw he
  simpa only [he, if_pos h] using hw


lemma hit_height {ω : Set Edge} {w : ℤ × ℤ} (hw : w ∈ cluster ω)
    (n : ℕ) (hn : (n : ℤ) ≤ w.2) : ∃ x : ℤ, (x, (n : ℤ)) ∈ cluster ω := by
  change Relation.ReflTransGen (Step ω) (0,0) w at hw
  induction hw with
  | refl =>
    have h : (n : ℤ) = 0 := by simp at hn; omega
    rw [h]
    exact ⟨0, Relation.ReflTransGen.refl⟩
  | @tail u v hu hs ih =>
    by_cases h : (n : ℤ) ≤ u.2
    · exact ih h
    · have hstep : v.2 ≤ u.2+1 := by
        rcases hs with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
        · rw [e]; simp [Prod.snd_add]
        · rw [e] at *; simp [Prod.snd_add]
        · rw [e]; simp [Prod.snd_add]
      have hv : v.2 = n := by omega
      exact ⟨v.1, by rw [← hv, Prod.eta]; exact hu.tail hs⟩

lemma infinite_height {ω : Set Edge} (hg : good ω) {r l : ℤ}
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hR : H false 0 r ∉ ω) (hL : H true 0 l ∉ ω)
    (hi : (cluster ω).Infinite) (n : ℕ) : ∃ x : ℤ, (x, (n : ℤ)) ∈ cluster ω := by
  by_contra hn
  let R (k : ℕ) := (evolve hg false (r,false) k).1
  let L (k : ℕ) := (evolve hg true (l,false) k).1
  let F (k : Fin n) : Set (ℤ × ℤ) := Set.Icc (-(L k)) (R k) ×ˢ ({(k.val : ℤ)} : Set ℤ)
  have hF (k : Fin n) : (F k).Finite := (Set.finite_Icc _ _).prod (Set.finite_singleton _)
  have hfin : (⋃ k, F k).Finite := Set.finite_iUnion hF
  apply hi (hfin.subset ?_)
  intro w hw
  obtain ⟨k, hk, hkr⟩ := evolve_bound hg false r hr hR hw
  obtain ⟨m, hm, hml⟩ := evolve_bound hg true l hl hL hw
  have hkm : k = m := by omega
  subst m
  have hk' : k < n := by
    by_contra! h
    exact hn (hit_height hw n (by rw [hk]; omega))
  refine Set.mem_iUnion.mpr ⟨⟨k,hk'⟩, ?_⟩
  have hr' : w.1 ≤ R k := by simpa [R, X] using hkr.1
  have hl' : -w.1 ≤ L k := by simpa [L, X] using hml.1
  exact ⟨⟨by change -(L k) ≤ w.1; omega, hr'⟩, hk⟩

def bounded_start (r l : ℤ) : Set (Set Edge) :=
  {ω | good ω ∧ H false 0 r ∉ ω ∧ H true 0 l ∉ ω ∧ (cluster ω).Infinite}

lemma exceed_tendsto (s : State) :
    Filter.Tendsto (fun n : ℕ => (↑c : ℝ≥0∞)⁻¹ * ((↑rate : ℝ≥0∞)^n * phi s))
      Filter.atTop (nhds 0) := by
  have hc : c ≠ 0 := by norm_num [c]
  have ht : t ≠ 0 := by norm_num [t]
  have hfinite : ((c : ℝ≥0∞)⁻¹ * phi s) ≠ ∞ := by
    rw [phi, ← ENNReal.coe_inv hc, ← ENNReal.coe_zpow ht,
      ← ENNReal.coe_mul, ← ENNReal.coe_mul]
    exact ENNReal.coe_ne_top
  have hlim := ENNReal.Tendsto.const_mul
    (a := (↑c : ℝ≥0∞)⁻¹ * phi s)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one rate_lt) (Or.inr hfinite)
  simp only [mul_zero] at hlim
  convert hlim using 1
  funext n
  ac_rfl

lemma bounded_null (r l : ℤ) (hr : 0 ≤ r) (hl : 0 ≤ l) :
    law (bounded_start r l) = 0 := by
  have hbound (n : ℕ) : law (bounded_start r l) ≤
      (↑c : ℝ≥0∞)⁻¹ * ((↑rate : ℝ≥0∞)^n * phi (r,false)) +
      (↑c : ℝ≥0∞)⁻¹ * ((↑rate : ℝ≥0∞)^n * phi (l,false)) := by
    have hs : bounded_start r l ⊆ exceed false n (r,false) ∪ exceed true n (l,false) := by
      rintro ω ⟨hg, hR, hL, hi⟩
      obtain ⟨x,hx⟩ := infinite_height hg hr hl hR hL hi n
      by_cases h : 0 ≤ x
      · obtain ⟨k,hk,hh⟩ := evolve_bound hg false r hr hR hx
        have : k = n := by simp at hk; omega
        subst k
        exact Or.inl (evolve_exceed hg false (r,false) n (h.trans (by simpa [X] using hh.1)))
      · obtain ⟨k,hk,hh⟩ := evolve_bound hg true l hl hL hx
        have : k = n := by simp at hk; omega
        subst k
        have hx' : 0 ≤ -x := by omega
        exact Or.inr (evolve_exceed hg true (l,false) n (hx'.trans (by simpa [X] using hh.1)))
    exact (measure_mono hs).trans ((measure_union_le _ _).trans
      (add_le_add (exceed_le false n _) (exceed_le true n _)))
  have ht := (exceed_tendsto (r,false)).add (exceed_tendsto (l,false))
  rw [add_zero] at ht
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hbound) bot_le

lemma infinite_null : law {ω | (cluster ω).Infinite} = 0 := by
  classical
  let E (z : ℕ × ℕ) := bounded_start z.1 z.2
  have hz (z : ℕ × ℕ) : law (E z) = 0 := bounded_null _ _ (by positivity) (by positivity)
  have hs : {ω : Set Edge | (cluster ω).Infinite} ⊆
      {ω | ¬ good ω} ∪ ⋃ z, E z := by
    intro ω hω
    by_cases hg : good ω
    · obtain ⟨r, hr⟩ := hg.2 false 0 0
      obtain ⟨l, hl⟩ := hg.2 true 0 0
      exact Or.inr (Set.mem_iUnion.mpr ⟨(r,l), hg,
        by simpa [hray] using hr, by simpa [hray] using hl, hω⟩)
    · exact Or.inl hg
  have hm := measure_iUnion_le (μ := law) E
  simp only [hz, tsum_zero] at hm
  exact le_antisymm ((measure_mono hs).trans ((measure_union_le _ _).trans
    (by simpa [bad_null] using hm))) bot_le

end SemiBound

theorem OMA.solution : type_of% @OMA.S_mo_116117.main := by
  have hz : theta SemiBound.param = 0 := by
    unfold theta
    rw [SemiBound.infinite_null, ENNReal.toReal_zero]
  have hb : BddAbove ((fun p : I => (p : ℝ)) '' {p | theta p = 0}) := by
    refine ⟨1, ?_⟩
    rintro x ⟨p, hp, rfl⟩
    exact p.property.2
  have hp : (SemiBound.param : ℝ) ≤ pc := le_csSup hb ⟨SemiBound.param, hz, rfl⟩
  exact lt_of_lt_of_le (by norm_num [SemiBound.param]) hp
