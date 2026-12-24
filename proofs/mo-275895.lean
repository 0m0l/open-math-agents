import OMAStatements.S_mo_275895

namespace OMA.S_mo_275895

def RegularWords {B : Type} (L : Set (List B)) : Prop :=
  ∃ (n : ℕ) (step : Fin n → B → Fin n) (s : Fin n) (F : Set (Fin n)),
    ∀ u, u ∈ L ↔ u.foldl step s ∈ F

structure Parser (X : Type) where
  Q : Type
  finite : Finite Q
  start : Q
  step : Q → X → Option Q
  accept : Set Q

def Parser.reads {X : Type} (P : Parser X) : P.Q → List X → Prop
  | q, [] => q ∈ P.accept
  | q, t :: ts => ∃ p, P.step q t = some p ∧ P.reads p ts

def Parser.edge {X : Type} (P : Parser X) (q r : P.Q) : Set X :=
  {t | P.step q t = some r}

def Value {X G : Type} [Group G] (f : X → G) (ts : List X) := (ts.map f).prod

def Represents {X G : Type} [Group G] (P : Parser X) (f : X → G) : Prop :=
  ∀ w, ∃! ts, P.reads P.start ts ∧ Value f ts = w

def Fraction (s : PowerSeries ℚ) : Prop :=
  ∃ p q : Polynomial ℚ, q ≠ 0 ∧ (q : PowerSeries ℚ) * s = (p : PowerSeries ℚ)

noncomputable def SeriesOf {X : Type} (R : X → ℕ → Prop) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (({t | R t k}.ncard : ℕ) : ℚ)

def CountableByFraction {X : Type} (R : X → ℕ → Prop) : Prop :=
  (∀ k, {t | R t k}.Finite) ∧ Fraction (SeriesOf R)

section Cost

variable {G J : Type} [Group G]

structure CostLaw (m : G → ℕ) : Prop where
  unit : m 1 = 0
  mul : ∀ x y, m (x * y) ≤ m x + m y
  proper : ∀ n, {x | m x ≤ n}.Finite

def Route (m : G → ℕ) (d : J → G) (e : J) : List G → J → ℕ → Prop
  | [], i, n => i = e ∧ n = 0
  | t :: ts, i, n => ∃ j k, Route m d e ts j k ∧ n = m ((d i)⁻¹ * t * d j) + k

def Move (m : G → ℕ) (d : J → G) (v w : J → ℕ) (t : G) (b : ℕ) : Prop :=
  (∃ h, w h = 0) ∧ ∀ h,
    (∀ g, b + w h ≤ v g + m ((d g)⁻¹ * t * d h)) ∧
    ∃ g, b + w h = v g + m ((d g)⁻¹ * t * d h)

structure Weights (X : Type) where
  S : Type
  finite : Finite S
  start : S
  step : S → X → S
  toll : S → X → ℕ
  last : S → ℕ

def Weights.total {X : Type} (A : Weights X) : A.S → List X → ℕ
  | s, [] => A.last s
  | s, t :: ts => A.toll s t + A.total (A.step s t) ts

def ModelsCost (m : G → ℕ) (d : J → G) (e : J) (A : Weights G)
    (v : A.S → J → ℕ) : Prop :=
  (∀ s u t b, (A.step s t = u ∧ A.toll s t = b) ↔ Move m d (v s) (v u) t b) ∧
  ∀ ts : List G, Route m d e ts e (m ts.prod) → A.total A.start ts = m ts.prod

private noncomputable def leastN (f : J → ℕ) := sInf (Set.range f)

private theorem leastN_le (f : J → ℕ) (j : J) : leastN f ≤ f j :=
  Nat.sInf_le (Set.mem_range_self j)

private theorem leastN_eq [Nonempty J] (f : J → ℕ) : ∃ j, leastN f = f j := by
  obtain ⟨j, hj⟩ := Nat.sInf_mem (Set.range_nonempty f)
  exact ⟨j, hj.symm⟩

private theorem move_unique {m : G → ℕ} {d : J → G} {v u w : J → ℕ}
    {t : G} {a b : ℕ} (hu : Move m d v u t a) (hw : Move m d v w t b) :
    u = w ∧ a = b := by
  have eq (h : J) : a + u h = b + w h := by
    apply le_antisymm
    · obtain ⟨g, hg⟩ := (hw.2 h).2
      exact ((hu.2 h).1 g).trans hg.ge
    · obtain ⟨g, hg⟩ := (hu.2 h).2
      exact ((hw.2 h).1 g).trans hg.ge
  obtain ⟨i, hi⟩ := hu.1
  obtain ⟨j, hj⟩ := hw.1
  have ha : a = b := by
    have hi' := eq i
    have hj' := eq j
    omega
  exact ⟨funext fun h => Nat.add_left_cancel (ha ▸ eq h : b + u h = b + w h), ha⟩

private theorem route_bound {m : G → ℕ} {d : J → G} {e : J}
    (hm : CostLaw m) (he : d e = 1) {ts : List G} {i : J} {n : ℕ}
    (hr : Route m d e ts i n) : m ((d i)⁻¹ * ts.prod) ≤ n := by
  induction ts generalizing i n with
  | nil =>
    obtain ⟨hi, hn⟩ := (show i = e ∧ n = 0 from hr)
    simp [hi, hn, he, hm.unit]
  | cons t ts ih =>
    obtain ⟨j, k, hj, rfl⟩ := (show ∃ j k, Route m d e ts j k ∧
      n = m ((d i)⁻¹ * t * d j) + k from hr)
    have h := (hm.mul ((d i)⁻¹ * t * d j) ((d j)⁻¹ * ts.prod)).trans
      (Nat.add_le_add (le_refl _) (ih hj))
    simpa only [List.prod_cons, mul_assoc, mul_inv_cancel_left] using h

private theorem total_bounds {m : G → ℕ} {d : J → G} {e : J}
    (A : Weights G) (v : A.S → J → ℕ)
    (hl : ∀ s, A.last s = v s e)
    (hm : ∀ s t, Move m d (v s) (v (A.step s t)) t (A.toll s t))
    (ts : List G) (s : A.S) :
    (∀ i n, Route m d e ts i n → A.total s ts ≤ v s i + n) ∧
    ∃ i n, Route m d e ts i n ∧ A.total s ts = v s i + n := by
  induction ts generalizing s with
  | nil =>
    constructor
    · intro i n hr
      rcases (show i = e ∧ n = 0 from hr) with ⟨rfl, rfl⟩
      simp [Weights.total, hl]
    · exact ⟨e, 0, ⟨rfl, rfl⟩, by simp [Weights.total, hl]⟩
  | cons t ts ih =>
    obtain ⟨up, hit⟩ := ih (A.step s t)
    simp only [Weights.total]
    constructor
    · intro i n hr
      obtain ⟨j, k, hj, rfl⟩ := (show ∃ j k, Route m d e ts j k ∧
        n = m ((d i)⁻¹ * t * d j) + k from hr)
      have ht := up j k hj
      have hs := ((hm s t).2 j).1 i
      omega
    · obtain ⟨j, k, hj, hk⟩ := hit
      obtain ⟨i, hi⟩ := ((hm s t).2 j).2
      refine ⟨i, m ((d i)⁻¹ * t * d j) + k, ?_, ?_⟩
      · exact ⟨j, k, hj, rfl⟩
      · omega

theorem cost_machine [Finite J] (m : G → ℕ) (d : J → G) (e : J)
    (hm : CostLaw m) (he : d e = 1) :
    ∃ (A : Weights G) (v : A.S → J → ℕ), ModelsCost m d e A v := by
  classical
  let hJ : Nonempty J := ⟨e⟩
  let fJ := Fintype.ofFinite J
  let cap : J → ℕ := fun h => Finset.univ.sup fun g => m ((d g)⁻¹ * d h)
  have hc (g h : J) : m ((d g)⁻¹ * d h) ≤ cap h :=
    Finset.le_sup (f := fun i => m ((d i)⁻¹ * d h)) (Finset.mem_univ g)
  let V := {v : J → ℕ // ∀ h, v h ≤ cap h}
  have hV : Finite V := by
    let f : V → (h : J) → Fin (cap h + 1) :=
      fun v h => ⟨v.val h, Nat.lt_succ_of_le (v.property h)⟩
    apply Finite.of_injective f
    intro v w hvw
    exact Subtype.ext (funext fun h => congrArg Fin.val (congrFun hvw h))
  let init : V := ⟨fun h => m (d h), fun h => by simpa [he] using hc e h⟩
  have go (v : V) (t : G) : ∃ p : V × ℕ, Move m d v.val p.1.val t p.2 := by
    let f : J → J → ℕ := fun h g => v.val g + m ((d g)⁻¹ * t * d h)
    let r := fun h => leastN (f h)
    let b := leastN r
    obtain ⟨j, hj⟩ : ∃ j, b = r j := leastN_eq r
    obtain ⟨g, hg⟩ : ∃ g, r j = f j g := leastN_eq (f j)
    have bound (h : J) : r h - b ≤ cap h := by
      have hmul := hm.mul ((d g)⁻¹ * t * d j) ((d j)⁻¹ * d h)
      rw [mul_assoc ((d g)⁻¹ * t), mul_inv_cancel_left] at hmul
      have hb : r h ≤ f h g := leastN_le _ _
      have := hc j h
      dsimp only [f] at hg hb
      omega
    let w : V := ⟨fun h => r h - b, bound⟩
    refine ⟨(w, b), ⟨j, show r j - b = 0 by omega⟩, ?_⟩
    intro h
    change (∀ g, b + (r h - b) ≤ f h g) ∧ ∃ g, b + (r h - b) = f h g
    rw [Nat.add_sub_of_le (show b ≤ r h from leastN_le _ _)]
    exact ⟨leastN_le (f h), leastN_eq (f h)⟩
  choose step hs using go
  let A : Weights G :=
    { S := V, finite := hV, start := init, step := fun s t => (step s t).1,
      toll := fun s t => (step s t).2, last := fun s => s.val e }
  let val : A.S → J → ℕ := fun s => (show V from s).val
  have hh : ∀ s t, Move m d (val s) (val (A.step s t)) t (A.toll s t) := hs
  refine ⟨A, val, ?_, ?_⟩
  · intro s u t b
    constructor
    · rintro ⟨rfl, rfl⟩
      exact hh s t
    · intro hu
      have h := move_unique (hh s t) hu
      exact ⟨Subtype.ext h.1, h.2⟩
  · intro ts hr
    obtain ⟨up, hit⟩ := total_bounds (e := e) A val (fun _ => rfl) hh ts A.start
    apply le_antisymm
    · have h : A.total A.start ts ≤ m (d e) + m ts.prod := up _ _ hr
      simpa [he, hm.unit] using h
    · obtain ⟨i, n, hi, hn⟩ := hit
      rw [hn]
      have h := (hm.mul (d i) ((d i)⁻¹ * ts.prod)).trans
        (Nat.add_le_add (le_refl _) (route_bound hm he hi))
      rw [mul_inv_cancel_left] at h
      exact h

end Cost
section Coxeter

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}

def InLetters (T : Finset B) (u : List B) : Prop := ∀ b ∈ u, b ∈ T

noncomputable def Par (cs : CoxeterSystem M W) (T : Finset B) : Subgroup W :=
  Subgroup.closure (cs.simple '' (T : Set B))

def Reduced (cs : CoxeterSystem M W) (u : List B) : Prop :=
  ∀ v, cs.wordProd v = cs.wordProd u → u.length ≤ v.length

def Wall (cs : CoxeterSystem M W) (r : W) : Prop :=
  ∃ (x : W) (s : B), r = x * cs.simple s * x⁻¹

noncomputable def steps (cs : CoxeterSystem M W) : List B → List W
  | [] => []
  | b :: u => cs.simple b :: (steps cs u).map (fun r => cs.simple b * r * (cs.simple b)⁻¹)

def crossed (cs : CoxeterSystem M W) (u : List B) : Set W := {r | r ∈ steps cs u}

def side (cs : CoxeterSystem M W) (r x : W) : Prop :=
  ∃ u, Reduced cs u ∧ cs.wordProd u = x ∧ r ∈ crossed cs u

def meetWall (cs : CoxeterSystem M W) (r t : W) : Prop :=
  ∀ i j : Prop, ∃ x, (side cs r x ↔ i) ∧ (side cs t x ↔ j)

noncomputable def simpleVec (b : B) : B → ℝ := Pi.single b 1

structure RootData (cs : CoxeterSystem M W) (I : Finset B) where
  order : B ↪ ℕ
  words : Set (List B)
  regular : RegularWords words
  best : ∀ u ∈ words, Reduced cs u ∧
    ∀ v, cs.wordProd v = cs.wordProd u → v.length = u.length →
      ¬ List.Lex (fun b c => order b < order c) v u
  factors : ∀ x u y, x ++ u ++ y ∈ words → u ∈ words
  unique : ∀ w, ∃! u, u ∈ words ∧ cs.wordProd u = w
  optimal : ∀ w, ∃ u, Reduced cs u ∧ cs.wordProd u = w ∧
    (u.filter (fun b => b ∈ I)).length = mI cs I w
  restricted : ∀ T u, Reduced cs u → (cs.wordProd u ∈ Par cs T ↔ InLetters T u)
  coset : ∀ x T, ∃ u v, x = u * v ∧ v ∈ Par cs T ∧
    ∀ a b, Reduced cs a → Reduced cs b → cs.wordProd a = u → cs.wordProd b ∈ Par cs T →
      Reduced cs (a ++ b)
  distinct : ∀ u, Reduced cs u → (steps cs u).Nodup
  separation : ∀ u, Reduced cs u → ∀ x r,
    r ∈ crossed cs u ↔ ¬ (side cs (x * r * x⁻¹) x ↔
      side cs (x * r * x⁻¹) (x * cs.wordProd u))
  form : (B → ℝ) →ₗ[ℝ] (B → ℝ) →ₗ[ℝ] ℝ
  symm : ∀ u v, form u v = form v u
  diag : ∀ b, form (simpleVec b) (simpleVec b) = 1
  offDiag : ∀ b c, b ≠ c → form (simpleVec b) (simpleVec c) ≤ 0
  act : W →* Module.End ℝ (B → ℝ)
  action : ∀ b v, act (cs.simple b) v =
    v - (2 * form v (simpleVec b)) • simpleVec b
  invariant : ∀ x u v, form (act x u) (act x v) = form u v
  root : W → B → ℝ
  simple : ∀ b, root (cs.simple b) = simpleVec b
  positive : ∀ r, Wall cs r → (∀ b, 0 ≤ root r b) ∧ form (root r) (root r) = 1
  conjugate : ∀ x r, Wall cs r →
    act x (root r) = root (x * r * x⁻¹) ∨ act x (root r) = -root (x * r * x⁻¹)
  signs : ∀ x r, Wall cs r → (side cs r x ↔ ∀ b, act x⁻¹ (root r) b ≤ 0)
  rootSupport : ∀ r, Wall cs r → ∀ T, (r ∈ Par cs T ↔ ∀ b, b ∉ T → root r b = 0)
  connected : ∀ r, Wall cs r → ∀ T : Finset B,
    (∃ b ∈ T, root r b ≠ 0) → (∃ c, c ∉ T ∧ root r c ≠ 0) →
    ∃ b ∈ T, ∃ c, c ∉ T ∧ root r b ≠ 0 ∧ root r c ≠ 0 ∧
      form (simpleVec b) (simpleVec c) ≠ 0
  heights : ∀ H : ℝ, {r | Wall cs r ∧ ∑ b, root r b ≤ H}.Finite
  angles : {z : ℝ | |z| < 1 ∧ ∃ r t, Wall cs r ∧ Wall cs t ∧ z = form (root r) (root t)}.Finite
  crossing : ∀ r t, Wall cs r → Wall cs t →
    (meetWall cs r t ↔ |form (root r) (root t)| < 1)

omit [Fintype B] in
private theorem min_word (cs : CoxeterSystem M W) (I : Finset B) (x : W) :
    ∃ u, cs.wordProd u = x ∧ (u.filter (fun b => b ∈ I)).length = mI cs I x := by
  obtain ⟨u, hu⟩ := cs.wordProd_surjective x
  unfold mI
  have h : {n | ∃ v, cs.wordProd v = x ∧ (v.filter (fun b => b ∈ I)).length = n}.Nonempty :=
    ⟨_, u, hu, rfl⟩
  exact Nat.sInf_mem h

omit [Fintype B] in
private theorem cost_on_word (cs : CoxeterSystem M W) (I : Finset B) (u : List B) :
    mI cs I (cs.wordProd u) ≤ (u.filter (fun b => b ∈ I)).length :=
  Nat.sInf_le (s := {n | ∃ v, cs.wordProd v = cs.wordProd u ∧
    (v.filter (fun b => b ∈ I)).length = n}) ⟨u, rfl, rfl⟩

private theorem concrete_cost (cs : CoxeterSystem M W) (I : Finset B)
    (h : ((Subgroup.closure (cs.simple '' {b | b ∉ I}) : Set W)).Finite) :
    CostLaw (mI cs I) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.eq_zero_of_le_zero
    simpa only [CoxeterSystem.wordProd_nil, List.filter_nil, List.length_nil] using
      cost_on_word cs I []
  · intro x y
    obtain ⟨u, hu, cu⟩ := min_word cs I x
    obtain ⟨v, hv, cv⟩ := min_word cs I y
    simpa only [CoxeterSystem.wordProd_append, hu, hv, List.filter_append, List.length_append,
      cu, cv] using cost_on_word cs I (u ++ v)
  · let P := Subgroup.closure (cs.simple '' {b | b ∉ I})
    have free (b : B) (hb : b ∉ I) : cs.simple b ∈ P :=
      Subgroup.subset_closure ⟨b, hb, rfl⟩
    have cover (n : ℕ) : ∃ F : Set W, F.Finite ∧
        ∀ u : List B, (u.filter (fun b => b ∈ I)).length ≤ n → cs.wordProd u ∈ F := by
      induction n with
      | zero =>
        refine ⟨(P : Set W), h, ?_⟩
        intro u hu
        induction u with
        | nil =>
          change cs.wordProd [] ∈ P
          rw [CoxeterSystem.wordProd_nil]
          exact P.one_mem
        | cons b u ih =>
          by_cases hb : b ∈ I
          · simp [hb] at hu
          · rw [CoxeterSystem.wordProd_cons]
            exact P.mul_mem (free b hb) (ih (by simpa [List.filter_cons, hb] using hu))
      | succ n ih =>
        obtain ⟨F, hF, hf⟩ := ih
        let y : B × W → W := fun p => cs.simple p.1 * p.2
        let Y : Set W := insert 1 (y '' ((Set.univ : Set B) ×ˢ F))
        have hY : Y.Finite := (((Set.finite_univ.prod hF).image y).insert 1)
        let mul : W × W → W := fun p => p.1 * p.2
        refine ⟨mul '' ((P : Set W) ×ˢ Y), (h.prod hY).image mul, ?_⟩
        intro u hu
        induction u with
        | nil =>
          refine ⟨(1, 1), ⟨P.one_mem, Set.mem_insert _ _⟩, ?_⟩
          simp [mul, CoxeterSystem.wordProd_nil]
        | cons b u ih =>
          rw [CoxeterSystem.wordProd_cons]
          by_cases hb : b ∈ I
          · simp [hb] at hu
            have hy : cs.simple b * cs.wordProd u ∈ Y :=
              Or.inr ⟨(b, cs.wordProd u), ⟨Set.mem_univ _, hf u hu⟩, rfl⟩
            exact ⟨(1, cs.simple b * cs.wordProd u), ⟨P.one_mem, hy⟩, one_mul _⟩
          · simp [hb] at hu
            obtain ⟨⟨x, z⟩, ⟨hx, hz⟩, hxz⟩ := ih hu
            change x * z = cs.wordProd u at hxz
            refine ⟨(cs.simple b * x, z), ⟨P.mul_mem (free b hb) hx, hz⟩, ?_⟩
            exact (mul_assoc _ _ _).trans (congrArg (cs.simple b * ·) hxz)
    intro n
    obtain ⟨F, hF, hf⟩ := cover n
    apply hF.subset
    intro x hx
    obtain ⟨u, hu, hc⟩ := min_word cs I x
    rw [← hu]
    exact hf u (hc.le.trans hx)

section RootProof

private def BestWord (cs : CoxeterSystem M W) (o : B ↪ ℕ) (u : List B) : Prop :=
  Reduced cs u ∧ ∀ v, cs.wordProd v = cs.wordProd u → v.length = u.length →
    ¬ List.Lex (fun b c => o b < o c) v u

private theorem lex_ctx (o : B ↪ ℕ) (x y : List B) {u v : List B}
    (hl : u.length = v.length) (h : List.Lex (fun b c => o b < o c) u v) :
    List.Lex (fun b c => o b < o c) (x ++ u ++ y) (x ++ v ++ y) := by
  induction x with
  | cons a x ih => exact .cons ih
  | nil =>
    simp only [List.nil_append]
    induction h with
    | nil => simp at hl
    | rel h => exact .rel h
    | cons _ ih => exact .cons (ih (by simpa using hl))

private theorem best_factor (cs : CoxeterSystem M W) (o : B ↪ ℕ)
    (x u y : List B) (hu : BestWord cs o (x ++ u ++ y)) : BestWord cs o u := by
  have eq (v : List B) (hv : cs.wordProd v = cs.wordProd u) :
      cs.wordProd (x ++ v ++ y) = cs.wordProd (x ++ u ++ y) := by
    simp only [CoxeterSystem.wordProd_append, hv]
  constructor
  · intro v hv
    simpa only [List.length_append, Nat.add_le_add_iff_right, Nat.add_le_add_iff_left] using
      hu.1 _ (eq v hv)
  · intro v hv hl hlex
    exact hu.2 _ (eq v hv) (by simp only [List.length_append, hl]) (lex_ctx o x y hl hlex)

private theorem best_unique (cs : CoxeterSystem M W) (o : B ↪ ℕ)
    {u v : List B} (hu : BestWord cs o u) (hv : BestWord cs o v)
    (h : cs.wordProd u = cs.wordProd v) : u = v := by
  have len := (hu.1 _ h.symm).antisymm (hv.1 _ h)
  have huv := hv.2 _ h len
  have hvu := hu.2 _ h.symm len.symm
  clear hu hv h
  induction u generalizing v with
  | nil => simpa using len.symm
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      obtain rfl : a = b := o.injective (le_antisymm
        (le_of_not_gt fun h => hvu (.rel h)) (le_of_not_gt fun h => huv (.rel h)))
      exact congrArg (List.cons a) (ih (by simpa using len)
        (fun h => huv (.cons h)) (fun h => hvu (.cons h)))

private theorem regular_foldr {Q : Type} [Finite Q] (s : Q) (f : B → Q → Q)
    (F : Set Q) (L : Set (List B)) (h : ∀ u, u ∈ L ↔ u.foldr f s ∈ F) :
    RegularWords L := by
  classical
  let _ := Fintype.ofFinite (Q → Q)
  let e := Fintype.equivFin (Q → Q)
  let step := fun (i : Fin (Fintype.card (Q → Q))) (b : B) => e (e.symm i ∘ f b)
  refine ⟨_, step, e id, {i | e.symm i s ∈ F}, fun u => ?_⟩
  have aux (v : List B) (g : Q → Q) : e.symm (v.foldl step (e g)) s = g (v.foldr f s) := by
    induction v generalizing g with
    | nil => simp
    | cons a v ih =>
      simp only [List.foldl_cons, List.foldr_cons, step, Equiv.symm_apply_apply]
      exact ih (g ∘ f a)
  change u ∈ L ↔ e.symm (u.foldl step (e id)) s ∈ F
  rw [aux]
  exact h u

private theorem best_exists (cs : CoxeterSystem M W) (o : B ↪ ℕ) (w : W) :
    ∃! u, BestWord cs o u ∧ cs.wordProd u = w := by
  classical
  suffices ∃ u, BestWord cs o u ∧ cs.wordProd u = w by
    obtain ⟨u, hu, e⟩ := this
    exact ⟨u, ⟨hu, e⟩, fun v hv => best_unique cs o hv.1 hu (hv.2.trans e.symm)⟩
  have lexmin (n : ℕ) (x : W) (h : ∃ v : List B, cs.wordProd v = x ∧ v.length = n) :
      ∃ u : List B, cs.wordProd u = x ∧ u.length = n ∧
        ∀ v, cs.wordProd v = x → v.length = n → ¬ List.Lex (fun b c => o b < o c) v u := by
    induction n generalizing x with
    | zero =>
      obtain ⟨u, eu, lu⟩ := h
      refine ⟨u, eu, lu, ?_⟩
      intro v _ lv hlex
      simp only [List.length_eq_zero_iff] at lu lv
      subst u v
      cases hlex
    | succ n ih =>
      let S := {k : ℕ | ∃ a : B, o a = k ∧ ∃ v : List B,
        cs.wordProd (a :: v) = x ∧ v.length = n}
      have hn : S.Nonempty := by
        obtain ⟨_ | ⟨a, v⟩, e, l⟩ := h
        · simp at l
        · exact ⟨_, a, rfl, v, e, by simpa using l⟩
      obtain ⟨a, ha, v, ev, lv⟩ := Nat.sInf_mem hn
      obtain ⟨u, eu, lu, mu⟩ := ih (cs.wordProd v) ⟨v, rfl, lv⟩
      refine ⟨a :: u, by simpa only [CoxeterSystem.wordProd_cons, eu] using ev,
        by simp [lu], ?_⟩
      rintro (_ | ⟨b, t⟩) et lt hlex
      · simp at lt
      have ht : t.length = n := by simpa using lt
      cases hlex with
      | rel hlt => exact (Nat.sInf_le (s := S) ⟨b, rfl, t, et, ht⟩).not_gt (ha ▸ hlt)
      | cons h =>
        apply mu t _ ht h
        exact mul_left_cancel (by simpa only [CoxeterSystem.wordProd_cons] using et.trans ev.symm)
  let S := {n : ℕ | ∃ v : List B, cs.wordProd v = w ∧ v.length = n}
  obtain ⟨v, ev⟩ := cs.wordProd_surjective w
  obtain ⟨u, eu, lu, mu⟩ := lexmin (sInf S) w (Nat.sInf_mem (show S.Nonempty from ⟨_, v, ev, rfl⟩))
  refine ⟨u, ⟨?_, ?_⟩, eu⟩
  · intro t et
    rw [lu]
    exact Nat.sInf_le (s := S) ⟨t, et.trans eu, rfl⟩
  · exact fun t et lt => mu t (et.trans eu) (lt.trans lu)

private theorem simple_in_par (cs : CoxeterSystem M W) {T : Finset B} {a : B} (ha : a ∈ T) :
    cs.simple a ∈ Par cs T := Subgroup.subset_closure ⟨a, ha, rfl⟩

private theorem letters_par (cs : CoxeterSystem M W) {T : Finset B} {u : List B}
    (h : InLetters T u) : cs.wordProd u ∈ Par cs T := by
  induction u with
  | nil => rw [CoxeterSystem.wordProd_nil]; exact (Par cs T).one_mem
  | cons a u ih =>
    rw [CoxeterSystem.wordProd_cons]
    exact (Par cs T).mul_mem (simple_in_par cs (h a (by simp)))
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem wall_conj (cs : CoxeterSystem M W) (x : W) {r : W} (hr : Wall cs r) :
    Wall cs (x * r * x⁻¹) := by
  obtain ⟨y, b, rfl⟩ := hr
  exact ⟨x * y, b, by group⟩

private theorem simple_wall (cs : CoxeterSystem M W) (b : B) : Wall cs (cs.simple b) :=
  ⟨1, b, by simp⟩

private theorem cross_cons (cs : CoxeterSystem M W) (a : B) (u : List B) (r : W) :
    r ∈ crossed cs (a :: u) ↔ r = cs.simple a ∨
      ∃ t ∈ crossed cs u, cs.simple a * t * (cs.simple a)⁻¹ = r := by
  simp only [crossed, Set.mem_setOf_eq, steps, List.mem_cons, List.mem_map]

private theorem cross_wall (cs : CoxeterSystem M W) {u : List B} {r : W}
    (h : r ∈ crossed cs u) : Wall cs r := by
  induction u generalizing r with
  | nil => simp [crossed, steps] at h
  | cons a u ih =>
    rcases (cross_cons cs a u r).mp h with e | ⟨t, ht, rfl⟩
    · rw [e]; exact simple_wall cs a
    · exact wall_conj cs _ (ih ht)

private theorem delete_step (cs : CoxeterSystem M W) {u : List B} {r : W}
    (h : r ∈ crossed cs u) :
    ∃ v : List B, v.Sublist u ∧ v.length + 1 = u.length ∧ cs.wordProd v = r * cs.wordProd u := by
  induction u generalizing r with
  | nil => simp [crossed, steps] at h
  | cons a u ih =>
    rcases (cross_cons cs a u r).mp h with e | ⟨t, ht, rfl⟩
    · refine ⟨u, List.sublist_cons_self _ _, rfl, ?_⟩
      rw [e, CoxeterSystem.wordProd_cons, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    · obtain ⟨v, hv, lv, ev⟩ := ih ht
      refine ⟨a :: v, hv.cons₂ _, by simp [lv], ?_⟩
      simp only [CoxeterSystem.wordProd_cons, ev, mul_assoc, inv_mul_cancel_left]

private theorem cross_par (cs : CoxeterSystem M W) {T : Finset B} {u : List B} {r : W}
    (hu : InLetters T u) (h : r ∈ crossed cs u) : r ∈ Par cs T := by
  induction u generalizing r with
  | nil => simp [crossed, steps] at h
  | cons a u ih =>
    have ha := simple_in_par cs (hu a (by simp))
    rcases (cross_cons cs a u r).mp h with e | ⟨t, ht, rfl⟩
    · rw [e]; exact ha
    · exact (Par cs T).mul_mem ((Par cs T).mul_mem ha
        (ih (fun b hb => hu b (List.mem_cons_of_mem a hb)) ht)) ((Par cs T).inv_mem ha)

private theorem cross_app (cs : CoxeterSystem M W) (a b : List B) (r : W)
    (h : r ∈ crossed cs (a ++ b)) :
    r ∈ crossed cs a ∨ ∃ t ∈ crossed cs b, cs.wordProd a * t * (cs.wordProd a)⁻¹ = r := by
  induction a generalizing r with
  | nil => exact Or.inr ⟨r, h, by simp [CoxeterSystem.wordProd_nil]⟩
  | cons i a ih =>
    rw [List.cons_append, cross_cons] at h
    rw [cross_cons]
    rcases h with h | ⟨s, hs, rfl⟩
    · exact Or.inl (.inl h)
    rcases ih s hs with ha | ⟨t, ht, rfl⟩
    · exact Or.inl (.inr ⟨s, ha, rfl⟩)
    · exact Or.inr ⟨t, ht, by rw [CoxeterSystem.wordProd_cons]; group⟩

private theorem red_tail (cs : CoxeterSystem M W) {a : B} {u : List B}
    (hu : Reduced cs (a :: u)) : Reduced cs u := by
  intro v hv
  simpa only [List.length_cons, Nat.succ_le_succ_iff] using
    hu (a :: v) (by simp only [CoxeterSystem.wordProd_cons, hv])

private theorem red_excludes (cs : CoxeterSystem M W) {a : B} {u : List B}
    (hu : Reduced cs (a :: u)) : cs.simple a ∉ crossed cs u := by
  intro h
  obtain ⟨v, _, hv, ev⟩ := delete_step cs h
  have l := hu v (ev.trans (cs.wordProd_cons a u).symm)
  simp only [List.length_cons] at l
  omega

private theorem red_distinct (cs : CoxeterSystem M W) (u : List B)
    (hu : Reduced cs u) : (steps cs u).Nodup := by
  induction u with
  | nil => simp [steps]
  | cons a u ih =>
    rw [steps, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨t, ht, he⟩ := List.mem_map.mp h
      have he' : t = cs.simple a := by
        apply mul_left_cancel (a := cs.simple a)
        apply mul_right_cancel (b := (cs.simple a)⁻¹)
        rw [he]; group
      exact red_excludes cs hu (he' ▸ ht)
    · exact (ih (red_tail cs hu)).map (fun _ _ e => mul_left_cancel (mul_right_cancel e))

private class Pres (cs : CoxeterSystem M W) : Prop where
  rel : ∀ a b, (cs.simple a * cs.simple b) ^ M a b = 1
  large : ∀ a b, a ≠ b → M a b = 0 ∨ 2 ≤ M a b
  sym : ∀ a b, M a b = M b a
  extend : ∀ {Y : Type} [Monoid Y] (f : B → Y), (∀ a b, (f a * f b) ^ M a b = 1) →
    ∃ F : W →* Y, ∀ a, F (cs.simple a) = f a

private def tog (P Q : Prop) : Prop := ¬ (P ↔ Q)

private def flick (a : W) : Function.End (W → Prop) :=
  fun p r => tog (r = a) (p (a⁻¹ * r * a))

private def hits (x a r : W) : ℕ → Prop → Prop
  | 0, p => p
  | n+1, p => hits x a r n (tog (r = x ^ n * a) p)

private theorem hits_next (x a r : W) (k : ℕ) (p : Prop) :
    hits x a r (k+1) p = hits x a r k (tog (r = x ^ k * a) p) := by rw [hits]

private theorem hits_twice (x a r : W) (m : ℕ) (hx : x ^ m = 1) (p : Prop) :
    hits x a r (m+m) p = p := by
  have split (k : ℕ) (q : Prop) :
      hits x a r (m+k) q = hits x a r m (hits x a r k q) := by
    induction k generalizing q with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, hits_next, pow_add, hx, one_mul, ih, hits_next x a r k q]
  rw [split m]
  have double (k : ℕ) (q : Prop) : hits x a r k (hits x a r k q) = q := by
    induction k generalizing q with
    | zero => rfl
    | succ k ih =>
      have commute (n : ℕ) (P Q : Prop) : tog P (hits x a r n Q) =
          hits x a r n (tog P Q) := by
        induction n generalizing Q with
        | zero => rfl
        | succ n iy =>
          rw [hits_next, iy, hits_next x a r n (tog P Q)]
          congr 1
          apply propext; unfold tog; tauto
      rw [hits_next, hits_next x a r k q, commute, ih]
      apply propext; unfold tog; tauto
  exact double m p

private theorem flick_rel (a b : W) (ha : a * a = 1) (hb : b * b = 1)
    (m : ℕ) (h : (a * b) ^ m = 1) : (flick a * flick b) ^ m = 1 := by
  let x := a * b
  have ea : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  have eb : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have e : a * x⁻¹ = x * a := by dsimp only [x]; rw [mul_inv_rev, eb, ea, mul_assoc]
  have ex (n : ℕ) : a * (x ^ n)⁻¹ = x ^ n * a := by
    rw [← inv_pow]
    exact (show SemiconjBy a x⁻¹ x from e).pow_right n
  have first (n : ℕ) (r t : W) : ((x^n)⁻¹ * r * x^n = t) =
      (r = x^n * t * (x^n)⁻¹) := by
    apply propext
    constructor
    · intro hh; rw [← hh]; group
    · intro hh; rw [hh]; group
  have rule (n : ℕ) (p : W → Prop) (r : W) :
      ((flick a * flick b) ^ n) p r =
        hits x a r (n+n) (p ((x^n)⁻¹ * r * x^n)) := by
    induction n generalizing p with
    | zero =>
      rw [pow_zero, pow_zero, inv_one, one_mul, mul_one]
      rfl
    | succ n ih =>
      have comp (f g : Function.End (W → Prop)) (q : W → Prop) :
          (f * g) q = f (g q) := rfl
      rw [pow_succ, comp, ih, show n+1+(n+1) = n+n+1+1 by omega,
        hits_next, hits_next]
      have c1 : (x^n * a * (x^n)⁻¹) = x^(n+n) * a := by
        rw [mul_assoc, ex, pow_add, mul_assoc]
      have c2 : (x^n * (a * b * a⁻¹) * (x^n)⁻¹) = x^(n+n+1) * a := by
        rw [ea]
        change x^n * (x * a) * (x^n)⁻¹ = _
        rw [mul_assoc, mul_assoc x a, ex, ← mul_assoc x, ← pow_succ', ← mul_assoc,
          ← pow_add, Nat.add_assoc]
      have c3 (s : W) : (a⁻¹ * s * a = b) = (s = a * b * a⁻¹) := by
        apply propext
        constructor
        · intro he; rw [← he]; group
        · intro he; rw [he]; group
      have last : b⁻¹ * (a⁻¹ * ((x^n)⁻¹ * r * x^n) * a) * b =
          (x^(n+1))⁻¹ * r * x^(n+1) := by
        rw [pow_succ]
        dsimp only [x]
        group
      rw [comp]
      unfold flick
      rw [c3, first, first, c1, c2, last]
  funext p r
  rw [rule, hits_twice _ _ _ m h, show x^m = 1 from h, inv_one, one_mul, mul_one]
  rfl

private theorem cross_eval (cs : CoxeterSystem M W) (pc : Pres cs) :
    ∃ f : W → W → Prop, (∀ u r, f (cs.wordProd u) r → r ∈ crossed cs u) ∧
      (∀ u, (steps cs u).Nodup → ∀ r, r ∈ crossed cs u → f (cs.wordProd u) r) := by
  obtain ⟨A, hA⟩ := pc.extend (fun a => flick (cs.simple a))
    (fun a b => flick_rel _ _ (cs.simple_mul_simple_self a) (cs.simple_mul_simple_self b)
      _ (pc.rel a b))
  let f := fun x => A x (fun _ => False)
  have nil (r : W) : ¬ f (cs.wordProd []) r := by
    dsimp only [f]
    rw [CoxeterSystem.wordProd_nil, map_one]
    exact id
  have cons (a : B) (u : List B) (r : W) : f (cs.wordProd (a :: u)) r ↔
      tog (r = cs.simple a) (f (cs.wordProd u) ((cs.simple a)⁻¹ * r * cs.simple a)) := by
    dsimp only [f]
    rw [CoxeterSystem.wordProd_cons, map_mul, hA]; rfl
  have sub (u : List B) (r : W) (h : f (cs.wordProd u) r) : r ∈ crossed cs u := by
    induction u generalizing r with
    | nil => exact (nil r h).elim
    | cons a u ih =>
      rw [cons] at h
      rw [cross_cons]
      by_cases e : r = cs.simple a
      · exact .inl e
      exact .inr ⟨_, ih _ (by unfold tog at h; exact not_not.mp fun hn => h (iff_of_false e hn)),
        by group⟩
  refine ⟨f, sub, ?_⟩
  intro u hu r h
  induction u generalizing r with
  | nil => simp [crossed, steps] at h
  | cons a u ih =>
    rw [cons]
    rw [steps, List.nodup_cons] at hu
    have ha : cs.simple a ∉ crossed cs u := fun h => hu.1
      (List.mem_map.mpr ⟨cs.simple a, h, by group⟩)
    intro e
    rcases (cross_cons cs a u r).mp h with rfl | ⟨t, ht, rfl⟩
    · have hh := e.mp rfl
      rw [inv_mul_cancel, one_mul] at hh
      exact ha (sub u _ hh)
    · have hh := ih (List.Nodup.of_map _ hu.2) t ht
      have eq := e.mpr (by simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
        using hh)
      have et : t = cs.simple a := by
        have := congrArg (fun z => (cs.simple a)⁻¹ * z * cs.simple a) eq
        simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_inv_cancel, mul_one, one_mul] using this
      exact ha (et ▸ ht)


private theorem card_red (cs : CoxeterSystem M W) (u : List B) (hu : (steps cs u).Nodup) :
    (crossed cs u).ncard = u.length := by
  classical
  have ht : crossed cs u = (↑(steps cs u).toFinset : Set W) := by ext; simp [crossed]
  rw [ht, Set.ncard_coe_finset, List.toFinset_card_of_nodup hu]
  clear ht hu
  induction u with
  | nil => simp [steps]
  | cons a u ih => simp [steps, ih]

private theorem card_steps_le (cs : CoxeterSystem M W) (u : List B) :
    (crossed cs u).ncard ≤ u.length := by
  classical
  have ht : crossed cs u = (↑(steps cs u).toFinset : Set W) := by ext; simp [crossed]
  rw [ht, Set.ncard_coe_finset]
  apply le_trans (List.toFinset_card_le (steps cs u))
  clear ht
  exact le_of_eq (by induction u <;> simp_all [steps])

private theorem red_prepend (cs : CoxeterSystem M W) [pc : Pres cs] {u : List B} {a : B}
    (hu : Reduced cs u) (ha : cs.simple a ∉ crossed cs u) : Reduced cs (a :: u) := by
  classical
  have hn : (steps cs (a :: u)).Nodup := by
    rw [steps, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨t, ht, he⟩ := List.mem_map.mp h
      have et : t = cs.simple a := by
        have e := congrArg (fun z => (cs.simple a)⁻¹ * z * cs.simple a) he
        simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_inv_cancel, mul_one, one_mul] using e
      exact ha (et ▸ ht)
    · exact (red_distinct cs u hu).map (fun _ _ e => mul_left_cancel (mul_right_cancel e))
  intro v ev
  obtain ⟨f, sub, full⟩ := cross_eval cs pc
  have large : crossed cs (a :: u) ⊆ crossed cs v := by
    intro r hr
    apply sub
    rw [ev]
    exact full _ hn _ hr
  rw [← card_red cs _ hn]
  exact (Set.ncard_le_ncard large (steps cs v).finite_toSet).trans (card_steps_le cs _)

private theorem side_step (cs : CoxeterSystem M W) [pc : Pres cs] {u : List B}
    (h : Reduced cs u) (r : W) : side cs r (cs.wordProd u) ↔ r ∈ crossed cs u := by
  obtain ⟨f, sub, full⟩ := cross_eval cs pc
  constructor
  · rintro ⟨v, hv, ev, ht⟩
    apply sub
    rw [← ev]
    exact full _ (red_distinct cs _ hv) _ ht
  · exact fun hr => ⟨u, h, rfl, hr⟩

private theorem red_sublist (cs : CoxeterSystem M W) [pc : Pres cs] (u : List B) :
    ∃ v : List B, v.Sublist u ∧ Reduced cs v ∧ cs.wordProd v = cs.wordProd u := by
  induction u with
  | nil => exact ⟨[], .refl _, fun v _ => Nat.zero_le _, rfl⟩
  | cons a u ih =>
    obtain ⟨v, hv, rv, ev⟩ := ih
    by_cases h : cs.simple a ∈ crossed cs v
    · obtain ⟨t, ht, lt, et⟩ := delete_step cs h
      refine ⟨t, (ht.trans hv).cons _, ?_, by rw [et, ev, CoxeterSystem.wordProd_cons]⟩
      intro w ew
      have he : cs.wordProd (a :: w) = cs.wordProd v := by
        rw [CoxeterSystem.wordProd_cons, ew, et, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
      have := rv _ he
      rw [List.length_cons] at this
      omega
    · exact ⟨a :: v, hv.cons₂ _, red_prepend cs rv h,
        by simp only [CoxeterSystem.wordProd_cons, ev]⟩

private theorem red_opt (cs : CoxeterSystem M W) [pc : Pres cs] (I : Finset B) (x : W) :
    ∃ u, Reduced cs u ∧ cs.wordProd u = x ∧
      (u.filter (fun b => b ∈ I)).length = mI cs I x := by
  obtain ⟨u, eu, cu⟩ := min_word cs I x
  obtain ⟨v, hv, rv, ev⟩ := red_sublist cs u
  refine ⟨v, rv, ev.trans eu, le_antisymm ?_ ?_⟩
  · exact (hv.filter (fun b => b ∈ I)).length_le.trans cu.le
  · simpa only [ev, eu] using cost_on_word cs I v

private theorem coset_aux (cs : CoxeterSystem M W) [pc : Pres cs] (T : Finset B) (a b : List B)
    (ha : ∀ v, (cs.wordProd a)⁻¹ * cs.wordProd v ∈ Par cs T → a.length ≤ v.length)
    (hb : Reduced cs b) (ib : InLetters T b) : Reduced cs (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons i a ih =>
    have ia : Reduced cs (i :: a) := by
      intro v ev
      apply ha
      rw [ev, inv_mul_cancel]
      exact (Par cs T).one_mem
    have ta : ∀ v, (cs.wordProd a)⁻¹ * cs.wordProd v ∈ Par cs T → a.length ≤ v.length := by
      intro v hv
      have := ha (i :: v) (by simpa only [CoxeterSystem.wordProd_cons, mul_inv_rev,
        mul_assoc, inv_mul_cancel_left] using hv)
      simpa using this
    rw [List.cons_append]
    apply red_prepend cs (ih ta)
    intro h
    rcases cross_app cs a b _ h with h' | ⟨t, ht, e⟩
    · exact red_excludes cs ia h'
    · have ht' := (Par cs T).inv_mem (cross_par cs ib ht)
      have e' : (cs.wordProd (i :: a))⁻¹ * cs.wordProd a = t⁻¹ := by
        rw [CoxeterSystem.wordProd_cons, ← e]; group
      have := ha a (by rw [e']; exact ht')
      simp at this

private theorem red_coset (cs : CoxeterSystem M W) [pc : Pres cs]
    (res : ∀ T u, Reduced cs u → cs.wordProd u ∈ Par cs T → InLetters T u)
    (x : W) (T : Finset B) :
    ∃ u v, x = u * v ∧ v ∈ Par cs T ∧
      ∀ a b, Reduced cs a → Reduced cs b → cs.wordProd a = u → cs.wordProd b ∈ Par cs T →
        Reduced cs (a ++ b) := by
  let S := {n : ℕ | ∃ a : List B, (cs.wordProd a)⁻¹ * x ∈ Par cs T ∧ a.length = n}
  obtain ⟨c, ec⟩ := cs.wordProd_surjective x
  have hn : S.Nonempty := ⟨_, c, by rw [ec, inv_mul_cancel]; exact (Par cs T).one_mem, rfl⟩
  obtain ⟨u, hu, lu⟩ := Nat.sInf_mem hn
  refine ⟨cs.wordProd u, (cs.wordProd u)⁻¹ * x, (mul_inv_cancel_left _ _).symm, hu, ?_⟩
  intro a b ha hb ea eb
  refine coset_aux cs T a b ?_ hb (res T b hb eb)
  intro v hv
  rw [ea] at hv
  have hv' : (cs.wordProd v)⁻¹ * x ∈ Par cs T := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
      (Par cs T).mul_mem ((Par cs T).inv_mem hv) hu
  exact (ha u ea.symm).trans (lu.le.trans (Nat.sInf_le (s := S) ⟨v, hv', rfl⟩))

private theorem side_act (cs : CoxeterSystem M W) [pc : Pres cs] (a : B) (x r : W) :
    side cs r (cs.simple a * x) ↔
    ¬ (r = cs.simple a ↔ side cs (cs.simple a * r * (cs.simple a)⁻¹) x) := by
  let c (t : W) := cs.simple a * t * (cs.simple a)⁻¹
  have cc (t) : c (c t) = t := by
    dsimp only [c]
    rw [← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul, mul_assoc,
      ← mul_inv_rev, cs.simple_mul_simple_self, inv_one, mul_one]
  have ca : c (cs.simple a) = cs.simple a := by dsimp only [c]; group
  have aux (u : List B) (h : Reduced cs (a :: u)) (t : W) :
      side cs t (cs.simple a * cs.wordProd u) ↔ ¬ (t = cs.simple a ↔ side cs (c t) (cs.wordProd u)) := by
    rw [← CoxeterSystem.wordProd_cons, side_step cs h, side_step cs (red_tail cs h), cross_cons]
    by_cases e : t = cs.simple a
    · rw [e, ca]
      simp [red_excludes cs h]
    rw [or_iff_right e, iff_false_left e, not_not]
    constructor
    · rintro ⟨v, hv, ev⟩
      change c v = t at ev
      rw [← ev, cc]; exact hv
    · exact fun hm => ⟨c t, hm, cc t⟩
  obtain ⟨v, rfl⟩ := cs.wordProd_surjective x
  obtain ⟨u, _, hu, eu⟩ := red_sublist cs v
  rw [← eu]
  by_cases ha : cs.simple a ∈ crossed cs u
  · obtain ⟨t, _, lt, et⟩ := delete_step cs ha
    have h : Reduced cs (a :: t) := by
      intro w ew
      rw [CoxeterSystem.wordProd_cons, et, ← mul_assoc, cs.simple_mul_simple_self, one_mul] at ew
      rw [List.length_cons, lt]; exact hu w ew
    have z := aux t h (c r)
    rw [cc, et, ← mul_assoc, cs.simple_mul_simple_self, one_mul] at z
    have e : c r = cs.simple a ↔ r = cs.simple a := by
      conv => lhs; rhs; rw [← ca]
      exact (Function.Involutive.injective cc).eq_iff
    rw [e] at z
    change _ ↔ ¬ (r = cs.simple a ↔ side cs (c r) (cs.wordProd u))
    tauto
  · exact aux u (red_prepend cs hu ha) r

private theorem side_toggle (cs : CoxeterSystem M W) [pc : Pres cs] (a : B) (x : W) :
    side cs (cs.simple a) (cs.simple a * x) ↔ ¬ side cs (cs.simple a) x := by
  rw [side_act, show cs.simple a * cs.simple a * (cs.simple a)⁻¹ = cs.simple a by group]
  simp

private theorem side_shift (cs : CoxeterSystem M W) [pc : Pres cs] (a : B) {r : W} (h : r ≠ cs.simple a)
    (x : W) : side cs r (cs.simple a * x) ↔ side cs (cs.simple a * r * (cs.simple a)⁻¹) x := by
  rw [side_act, iff_false_left h, not_not]

private theorem red_sep (cs : CoxeterSystem M W) [pc : Pres cs] (u : List B) (hu : Reduced cs u) (x r : W) :
    r ∈ crossed cs u ↔ ¬ (side cs (x * r * x⁻¹) x ↔
      side cs (x * r * x⁻¹) (x * cs.wordProd u)) := by
  obtain ⟨v, rfl⟩ := cs.wordProd_surjective x
  induction v with
  | nil =>
    have h : ¬ side cs r 1 := by
      rw [← cs.wordProd_nil, side_step cs (show Reduced cs [] from fun _ _ => Nat.zero_le _)]
      simp [crossed, steps]
    simp [CoxeterSystem.wordProd_nil, h, side_step cs hu]
  | cons a v ih =>
    rw [CoxeterSystem.wordProd_cons, mul_assoc (cs.simple a) (cs.wordProd v) (cs.wordProd u),
      side_act, side_act cs a (cs.wordProd v * cs.wordProd u)]
    have e : cs.simple a * (cs.simple a * cs.wordProd v * r * (cs.simple a * cs.wordProd v)⁻¹) *
        (cs.simple a)⁻¹ = cs.wordProd v * r * (cs.wordProd v)⁻¹ := by
      simp only [mul_inv_rev, cs.inv_simple, mul_assoc, ← mul_assoc (cs.simple a) (cs.simple a),
        cs.simple_mul_simple_self, one_mul, mul_one]
    rw [e]
    tauto

private def ElemWall (cs : CoxeterSystem M W) (r : W) : Prop :=
  Wall cs r ∧ ∀ t, Wall cs t → (∀ x, side cs r x → side cs t x) → t = r

private theorem simple_elem (cs : CoxeterSystem M W) [pc : Pres cs] (a : B) :
    ElemWall cs (cs.simple a) := by
  have hs : Reduced cs [a] := red_prepend cs (fun v _ => Nat.zero_le _) (by simp [crossed, steps])
  refine ⟨simple_wall cs a, ?_⟩
  intro t _ ht
  have h := ht (cs.wordProd [a]) ((side_step cs hs _).mpr (by simp [crossed, steps]))
  simpa [crossed, steps] using (side_step cs hs _).mp h

private theorem side_head (cs : CoxeterSystem M W) [pc : Pres cs] {a : B} {u : List B}
    (h : Reduced cs (a :: u)) :
    side cs (cs.simple a) (cs.wordProd (a :: u)) :=
  (side_step cs h _).mpr ((cross_cons cs a u _).mpr (.inl rfl))

private theorem best_cons (cs : CoxeterSystem M W) [pc : Pres cs] (o : B ↪ ℕ) (a : B) (u : List B) :
    BestWord cs o (a :: u) ↔ BestWord cs o u ∧ ¬ side cs (cs.simple a) (cs.wordProd u) ∧
      ∀ b, side cs (cs.simple b) (cs.wordProd (a :: u)) → o a ≤ o b := by
  constructor
  · intro h
    have hu := best_factor cs o [a] u [] (by simpa using h)
    refine ⟨hu, fun hs => red_excludes cs h.1 ((side_step cs hu.1 _).mp hs), ?_⟩
    intro b hb
    obtain ⟨v, _, lv, ev⟩ := delete_step cs ((side_step cs h.1 _).mp hb)
    exact le_of_not_gt fun hlt => h.2 (b :: v)
      (by rw [CoxeterSystem.wordProd_cons, ev, ← mul_assoc, cs.simple_mul_simple_self, one_mul])
      lv (.rel hlt)
  · rintro ⟨hu, ha, hm⟩
    have hr := red_prepend cs hu.1 (fun h => ha ((side_step cs hu.1 _).mpr h))
    refine ⟨hr, ?_⟩
    intro v ev lv hlex
    have rv : Reduced cs v := fun t et => lv.le.trans (hr _ (et.trans ev))
    cases hlex with
    | nil => simp at lv
    | rel h =>
      have hs := side_head cs rv
      rw [ev] at hs
      exact (hm _ hs).not_gt h
    | cons h =>
      simp only [CoxeterSystem.wordProd_cons] at ev
      exact hu.2 _ (mul_left_cancel ev) (by simpa using lv) h

private theorem elem_back (cs : CoxeterSystem M W) [pc : Pres cs] {a : B} {x t : W}
    (hx : ¬ side cs (cs.simple a) x) (ht : ElemWall cs t) (hne : t ≠ cs.simple a)
    (hs : side cs (cs.simple a * t * (cs.simple a)⁻¹) x) :
    ElemWall cs (cs.simple a * t * (cs.simple a)⁻¹) := by
  refine ⟨wall_conj cs _ ht.1, ?_⟩
  intro r hr hd
  have hne' : r ≠ cs.simple a := fun e => hx (e ▸ hd x hs)
  have eh := ht.2 _ (wall_conj cs (cs.simple a) hr) (fun y hy => by
    apply (side_shift cs a hne' y).mp
    apply hd
    apply (side_shift cs a hne _).mp
    rwa [← mul_assoc, cs.simple_mul_simple_self, one_mul])
  rw [← eh, ← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul,
    mul_assoc, ← mul_inv_rev, cs.simple_mul_simple_self, inv_one, mul_one]

private theorem best_regular (cs : CoxeterSystem M W) [pc : Pres cs] (o : B ↪ ℕ)
    (fin : {r | ElemWall cs r}.Finite) : RegularWords {u | BestWord cs o u} := by
  classical
  let E := {r // ElemWall cs r}
  let _ : Finite E := fin
  let Q := Option (Set E)
  let read : W → Set E := fun x => {r | side cs r.val x}
  let simple : B → E := fun b => ⟨cs.simple b, simple_elem cs b⟩
  let next (a : B) (p : Set E) : Set E := {t | t.val = cs.simple a ∨
    ∃ r ∈ p, r.val = cs.simple a * t.val * (cs.simple a)⁻¹}
  have update (a : B) (x : W) (hx : simple a ∉ read x) :
      next a (read x) = read (cs.simple a * x) := by
    ext t
    change (t.val = cs.simple a ∨ ∃ r ∈ read x, r.val = cs.simple a * t.val * (cs.simple a)⁻¹) ↔
      side cs t.val (cs.simple a * x)
    by_cases e : t.val = cs.simple a
    · rw [e]
      simp only [true_or, iff_true, true_iff]
      exact (side_toggle cs a x).mpr hx
    rw [side_shift cs a e x, or_iff_right e]
    constructor
    · rintro ⟨r, hr, er⟩
      rw [← er]; exact hr
    · exact fun hs => ⟨⟨_, elem_back cs (a := a) (x := x) hx t.property e hs⟩, hs, rfl⟩
  let f : B → Q → Q := fun a q => q.bind fun p =>
    if simple a ∉ p ∧ (∀ b, simple b ∈ next a p → o a ≤ o b)
    then some (next a p) else none
  let z := some (read (cs.wordProd []))
  have run (u : List B) : u.foldr f z =
      if BestWord cs o u then some (read (cs.wordProd u)) else none := by
    induction u with
    | nil =>
      have h : BestWord cs o [] := by
        refine ⟨fun _ _ => Nat.zero_le _, ?_⟩
        intro v _ _ hl; cases hl
      rw [if_pos h]; rfl
    | cons a u ih =>
      rw [List.foldr_cons, ih, best_cons]
      by_cases h : BestWord cs o u
      · rw [if_pos h]
        simp only [f, Option.bind_some, h, true_and, CoxeterSystem.wordProd_cons]
        by_cases ha : simple a ∈ read (cs.wordProd u)
        · rw [if_neg (fun hc => hc.1 ha), if_neg (fun hc => hc.1 ha)]
        · have e := update a _ ha
          by_cases hb : ∀ b, simple b ∈ next a (read (cs.wordProd u)) → o a ≤ o b
          · have hb' : ∀ b, side cs (cs.simple b) (cs.simple a * cs.wordProd u) → o a ≤ o b := by
              rw [e] at hb
              exact hb
            have ha' : ¬side cs (cs.simple a) (cs.wordProd u) := ha
            rw [if_pos (And.intro ha hb), if_pos (And.intro ha' hb'), e]
          · rw [if_neg (fun hc => hb hc.2)]
            symm
            apply if_neg
            intro hc
            apply hb
            rw [e]
            exact hc.2
      · rw [if_neg h, if_neg (fun hc => h hc.1)]
        rfl
  apply regular_foldr z f {q | q ≠ none}
  intro u
  simp only [Set.mem_setOf_eq, run]
  split <;> simp_all

private abbrev RFForm (B : Type) := (B → ℝ) →ₗ[ℝ] (B → ℝ) →ₗ[ℝ] ℝ

private structure Geom (cs : CoxeterSystem M W) where
  F : RFForm B
  sym : ∀ u v, F u v = F v u
  diag : ∀ b, F (simpleVec b) (simpleVec b) = 1
  off : ∀ b c, b ≠ c → F (simpleVec b) (simpleVec c) ≤ 0
  A : W →* Module.End ℝ (B → ℝ)
  reflect : ∀ b v, A (cs.simple b) v = v - (2 * F v (simpleVec b)) • simpleVec b
  iso : ∀ x u v, F (A x u) (A x v) = F u v
  ascent : ∀ x b, ¬ side cs (cs.simple b) x⁻¹ → ∀ i, 0 ≤ A x (simpleVec b) i

private theorem sv_apply (a b : B) : simpleVec a b = if b = a then 1 else 0 := by
  by_cases h : b = a <;> simp [simpleVec, Pi.single_apply, h, Ne.symm]

private theorem sv_sum (v : B → ℝ) : ∑ b, v b • simpleVec b = v := by
  ext i
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sv_apply]

private theorem rf_sum (F : RFForm B) (u v : B → ℝ) :
    (∑ b, u b * F (simpleVec b) v) = F u v := by
  conv => rhs; rw [← sv_sum u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

variable {cs : CoxeterSystem M W} [pc : Pres cs]

private theorem act_mul (g : Geom cs) (x y : W) (v : B → ℝ) :
    g.A (x * y) v = g.A x (g.A y v) := by rw [map_mul]; rfl

private theorem act_one (g : Geom cs) (v : B → ℝ) : g.A 1 v = v := by rw [map_one]; rfl

private theorem act_cancel (g : Geom cs) (x : W) (v : B → ℝ) :
    g.A x (g.A x⁻¹ v) = v := by rw [← act_mul, mul_inv_cancel, act_one]

private theorem act_pull (g : Geom cs) (x : W) (u v : B → ℝ) :
    g.F (g.A x u) v = g.F u (g.A x⁻¹ v) := by
  rw [← g.iso x u (g.A x⁻¹ v), act_cancel]

private theorem act_self (g : Geom cs) (a : B) :
    g.A (cs.simple a) (simpleVec a) = -simpleVec a := by
  rw [g.reflect, g.diag, mul_one, two_smul]
  abel

private theorem act_other (g : Geom cs) {a b : B} (h : b ≠ a) (v : B → ℝ) :
    g.A (cs.simple a) v b = v b := by
  simp [g.reflect, Pi.sub_apply, Pi.smul_apply, sv_apply, h]

private theorem act_inj (g : Geom cs) : Function.Injective g.A := by
  have ker (x : W) (e : g.A x = 1) : x = 1 := by
    obtain ⟨u, eu⟩ := cs.wordProd_surjective x⁻¹
    obtain ⟨v, _, rv, ev⟩ := red_sublist cs u
    have ex := ev.trans eu
    cases v with
    | nil =>
      rw [CoxeterSystem.wordProd_nil] at ex
      exact inv_eq_one.mp ex.symm
    | cons a v =>
      have ha := red_excludes cs rv
      have ez : (cs.wordProd v)⁻¹ = x * cs.simple a := by
        rw [CoxeterSystem.wordProd_cons] at ex
        have : x = (cs.simple a * cs.wordProd v)⁻¹ := by rw [ex, inv_inv]
        rw [this]; group
      have hp := g.ascent (cs.wordProd v)⁻¹ a (by
        rw [inv_inv]; exact fun h => ha ((side_step cs (red_tail cs rv) _).mp h)) a
      rw [ez, act_mul, e, act_self] at hp
      change (0 : ℝ) ≤ (-simpleVec a) a at hp
      norm_num [sv_apply] at hp
  intro x y e
  exact mul_inv_eq_one.mp (ker _ (by rw [map_mul, e, ← map_mul, mul_inv_cancel, map_one]))

private theorem conj_formula (g : Geom cs) (x : W) (a : B) (v : B → ℝ) :
    g.A (x * cs.simple a * x⁻¹) v = v - (2 * g.F v (g.A x (simpleVec a))) •
      g.A x (simpleVec a) := by
  have h : g.F (g.A x⁻¹ v) (simpleVec a) = g.F v (g.A x (simpleVec a)) := by
    rw [act_pull, inv_inv]
  rw [act_mul, act_mul, g.reflect, map_sub, map_smul, act_cancel, h]

private def PosFor (g : Geom cs) (r : W) (v : B → ℝ) : Prop :=
  (∀ b, 0 ≤ v b) ∧ g.F v v = 1 ∧
    ∀ u, g.A r u = u - (2 * g.F u v) • v

open scoped Classical in
private theorem sign_rep (g : Geom cs) (x : W) (a : B) :
    if side cs (cs.simple a) x⁻¹ then ∀ i, g.A x (simpleVec a) i ≤ 0
    else ∀ i, 0 ≤ g.A x (simpleVec a) i := by
  classical
  split
  next h =>
    have ht : ¬ side cs (cs.simple a) (x * cs.simple a)⁻¹ := by
      rw [mul_inv_rev, cs.inv_simple, side_toggle]; exact not_not.mpr h
    intro i
    have hp := g.ascent _ _ ht i
    rw [act_mul, act_self, map_neg, Pi.neg_apply] at hp
    exact neg_nonneg.mp hp
  next h => exact g.ascent x a h

private theorem pos_exists (g : Geom cs) {r : W} (hr : Wall cs r) : ∃ v, PosFor g r v := by
  obtain ⟨x, a, rfl⟩ := hr
  have hh : g.F (g.A x (simpleVec a)) (g.A x (simpleVec a)) = 1 :=
    (g.iso _ _ _).trans (g.diag a)
  by_cases h : side cs (cs.simple a) x⁻¹
  · refine ⟨-g.A x (simpleVec a), ?_, by simp [hh], ?_⟩
    · have hp := sign_rep g x a
      rw [if_pos h] at hp
      exact fun i => neg_nonneg.mpr (hp i)
    · intro u
      simp only [conj_formula, map_neg, mul_neg, neg_smul, smul_neg, neg_neg]
  · exact ⟨_, g.ascent _ _ h, hh, conj_formula g x a⟩

private noncomputable def rt (g : Geom cs) (r : W) : B → ℝ := by
  classical
  exact if h : Wall cs r then (pos_exists g h).choose else 0

private theorem rt_prop (g : Geom cs) {r : W} (hr : Wall cs r) : PosFor g r (rt g r) := by
  classical
  rw [rt, dif_pos hr]
  exact (pos_exists g hr).choose_spec

private theorem nonzero_norm (g : Geom cs) {v : B → ℝ} (h : g.F v v = 1) : v ≠ 0 := by
  intro e
  simp [e] at h

private theorem norm_pos (g : Geom cs) {v : B → ℝ} (p : ∀ i, 0 ≤ v i) (h : g.F v v = 1) :
    ∃ i, 0 < v i := by
  by_contra! he
  exact nonzero_norm g h (funext fun i => (he i).antisymm (p i))

private theorem root_formula_unique (g : Geom cs) {r : W} (hr : Wall cs r) {v : B → ℝ}
    (h : g.F v v = 1) (e : ∀ u, g.A r u = u - (2 * g.F u v) • v) :
    v = rt g r ∨ v = -rt g r := by
  obtain ⟨_, hn, he⟩ := rt_prop g hr
  have a := he v
  rw [e, h, mul_one] at a
  have b : v = g.F v (rt g r) • rt g r := by
    have d := sub_right_inj.mp a
    rw [mul_smul] at d
    exact smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) d
  have c : g.F v (rt g r) * g.F v (rt g r) = 1 := by
    have q := congrArg (fun y => g.F y y) b
    simp only [h, map_smul, LinearMap.smul_apply, smul_eq_mul, hn, mul_one] at q
    exact q.symm
  rcases mul_self_eq_one_iff.mp c with hp | hm
  · exact Or.inl (b.trans (by rw [hp, one_smul]))
  · exact Or.inr (b.trans (by rw [hm, neg_one_smul]))

private theorem rt_simple (g : Geom cs) (b : B) : rt g (cs.simple b) = simpleVec b := by
  rcases root_formula_unique g (simple_wall cs b) (g.diag b) (g.reflect b) with e | e
  · exact e.symm
  · have h := (rt_prop g (simple_wall cs b)).1 b
    have he := congrFun e b
    simp only [sv_apply, ↓reduceIte, Pi.neg_apply] at he
    linarith

private theorem rt_conj (g : Geom cs) (x : W) {r : W} (hr : Wall cs r) :
    g.A x (rt g r) = rt g (x * r * x⁻¹) ∨ g.A x (rt g r) = -rt g (x * r * x⁻¹) := by
  obtain ⟨_, hn, he⟩ := rt_prop g hr
  apply root_formula_unique g (wall_conj cs x hr) ((g.iso _ _ _).trans hn)
  intro u
  rw [act_mul, act_mul, he, map_sub, map_smul, act_cancel, act_pull, inv_inv]

private theorem rt_inj (g : Geom cs) {r t : W} (hr : Wall cs r) (ht : Wall cs t)
    (e : rt g r = rt g t) : r = t := by
  apply act_inj g
  apply LinearMap.ext
  intro v
  rw [(rt_prop g hr).2.2, (rt_prop g ht).2.2, e]

private theorem rt_other (g : Geom cs) (a : B) {r : W} (hr : Wall cs r)
    (hne : r ≠ cs.simple a) : ∃ i, i ≠ a ∧ 0 < rt g r i := by
  by_contra! hn
  have h0 : rt g r = rt g r a • simpleVec a := by
    ext i
    by_cases hi : i = a
    · simp [hi, sv_apply]
    · simpa [sv_apply, hi] using (hn i hi).antisymm ((rt_prop g hr).1 i)
  have h1 := (rt_prop g hr).2.1
  conv at h1 => lhs; rw [h0]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, g.diag, mul_one] at h1
  rcases mul_self_eq_one_iff.mp h1 with h | h
  · apply hne
    apply rt_inj g hr (simple_wall cs a)
    rw [h0, h, one_smul, rt_simple]
  · have := (rt_prop g hr).1 a
    linarith

private theorem rt_shift (g : Geom cs) (a : B) {r : W} (hr : Wall cs r)
    (hne : r ≠ cs.simple a) : g.A (cs.simple a) (rt g r) =
      rt g (cs.simple a * r * (cs.simple a)⁻¹) := by
  apply (rt_conj g (cs.simple a) hr).resolve_right
  intro e
  obtain ⟨i, hi, hp⟩ := rt_other g a hr hne
  have h := congrFun e i
  rw [act_other g hi, Pi.neg_apply] at h
  exact (not_lt.mpr (h.le.trans (neg_nonpos.mpr
    ((rt_prop g (wall_conj cs (cs.simple a) hr)).1 i)))) hp

open scoped Classical in
private theorem sign_exact (g : Geom cs) (x r : W) (hr : Wall cs r) :
    g.A x⁻¹ (rt g r) =
      (if side cs r x then -rt g (x⁻¹ * r * x) else rt g (x⁻¹ * r * x)) := by
  obtain ⟨u, rfl⟩ := cs.wordProd_surjective x
  induction u generalizing r with
  | nil =>
    have h : ¬ side cs r (cs.wordProd []) := by
      rw [side_step cs (show Reduced cs [] from fun _ _ => Nat.zero_le _)]
      simp [crossed, steps]
    rw [if_neg h, CoxeterSystem.wordProd_nil, inv_one, act_one, one_mul, mul_one]
  | cons a u ih =>
    rw [CoxeterSystem.wordProd_cons, mul_inv_rev, act_mul, cs.inv_simple]
    by_cases h : r = cs.simple a
    · subst r
      have e : cs.simple a * cs.simple a * cs.simple a = cs.simple a := by
        rw [cs.simple_mul_simple_self, one_mul]
      have h' := ih _ hr
      rw [rt_simple] at h'
      rw [rt_simple, act_self, map_neg, h', side_toggle]
      simp only [mul_assoc, ← mul_assoc (cs.simple a) (cs.simple a),
        cs.simple_mul_simple_self, one_mul]
      split <;> simp_all
    · have hh := wall_conj cs (cs.simple a) hr
      rw [rt_shift g a hr h, ih _ hh]
      rw [side_shift cs a h, cs.inv_simple]
      simp only [mul_assoc]

private theorem rt_signs (g : Geom cs) (x r : W) (hr : Wall cs r) :
    side cs r x ↔ ∀ b, g.A x⁻¹ (rt g r) b ≤ 0 := by
  have hw := wall_conj cs x⁻¹ hr
  rw [inv_inv] at hw
  obtain ⟨hp, hn, _⟩ := rt_prop g hw
  rw [sign_exact g x r hr]
  split
  next h => exact iff_of_true h (fun i => neg_nonpos.mpr (hp i))
  next h =>
    obtain ⟨i, hi⟩ := norm_pos g hp hn
    exact iff_of_false h (fun H => hi.not_ge (H i))

private theorem par_fixed (g : Geom cs) {T : Finset B} {x : W}
    (h : x ∈ Par cs T) {i : B} (hi : i ∉ T) (v : B → ℝ) : g.A x v i = v i := by
  induction h using Subgroup.closure_induction generalizing v with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact act_other g (a := a) (b := i) (fun e => hi (by rw [e]; exact ha)) v
  | one => rw [act_one]
  | mul x y _ _ ix iy => rw [act_mul, ix, iy]
  | inv x _ ix => exact (ix (g.A x⁻¹ v) |>.symm.trans (congrFun (act_cancel g x v) i))

private theorem rt_sup_one (g : Geom cs) {r : W} (hr : Wall cs r) {T : Finset B}
    (h : r ∈ Par cs T) {i : B} (hi : i ∉ T) : rt g r i = 0 := by
  have e := par_fixed g h hi (rt g r)
  rw [(rt_prop g hr).2.2, (rt_prop g hr).2.1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
  linarith

private theorem in_par_word (cs : CoxeterSystem M W) {x : W} {T : Finset B} (h : x ∈ Par cs T) :
    ∃ u, InLetters T u ∧ cs.wordProd u = x := by
  induction h using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨[a], by simpa [InLetters] using ha,
      by simp [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil]⟩
  | one => exact ⟨[], by simp [InLetters], cs.wordProd_nil⟩
  | mul x y _ _ ix iy =>
    obtain ⟨u, hu, rfl⟩ := ix
    obtain ⟨v, hv, rfl⟩ := iy
    exact ⟨u ++ v, fun b hb => (List.mem_append.mp hb).elim (hu b) (hv b),
      cs.wordProd_append u v⟩
  | inv x _ ix =>
    obtain ⟨u, hu, rfl⟩ := ix
    refine ⟨u.reverse, fun b hb => hu b (List.mem_reverse.mp hb), ?_⟩
    suffices aux : ∀ w : List B, cs.wordProd w.reverse = (cs.wordProd w)⁻¹ from aux u
    intro w
    induction w with
    | nil => simp [CoxeterSystem.wordProd_nil]
    | cons a w ih =>
      simp only [List.reverse_cons, CoxeterSystem.wordProd_append, ih,
        CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one, mul_inv_rev,
        cs.inv_simple]

private theorem red_par (g : Geom cs) (T : Finset B) (u : List B) (hu : Reduced cs u) :
    cs.wordProd u ∈ Par cs T ↔ InLetters T u := by
  refine ⟨?_, letters_par cs⟩
  intro h
  induction u with
  | nil => simp [InLetters]
  | cons a u ih =>
    obtain ⟨v, hv, ev⟩ := in_par_word cs h
    obtain ⟨t, ht, rt', et⟩ := red_sublist cs v
    have hs := side_head cs hu
    rw [← ev, ← et, side_step cs rt'] at hs
    have hp := cross_par cs (u := t) (T := T) (fun b hb => hv b (ht.subset hb)) hs
    have ha : a ∈ T := by
      by_contra ha
      have := rt_sup_one g (simple_wall cs a) hp ha
      simp [rt_simple, sv_apply] at this
    have hp' : cs.wordProd u ∈ Par cs T := by
      rw [CoxeterSystem.wordProd_cons] at h
      simpa only [inv_mul_cancel_left] using
        (Par cs T).mul_mem ((Par cs T).inv_mem hp) h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih (red_tail cs hu) hp' b hb

private noncomputable def htSq (g : Geom cs) (r : W) := (∑ b, rt g r b) ^ 2

private theorem pair_max (g : Geom cs) {r : W} (hr : Wall cs r) :
    ∃ a, 0 < rt g r a ∧ 0 < g.F (rt g r) (simpleVec a) ∧
      1 ≤ (∑ b, rt g r b) * g.F (rt g r) (simpleVec a) := by
  obtain ⟨hp, hn, _⟩ := rt_prop g hr
  obtain ⟨k, hk⟩ := norm_pos g hp hn
  let S := Finset.univ.filter fun i => 0 < rt g r i
  have hs : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image (fun i => g.F (simpleVec i) (rt g r)) hs
  have h : 1 ≤ (∑ b, rt g r b) * g.F (rt g r) (simpleVec a) := by
    rw [← hn, ← rf_sum g.F (rt g r) (rt g r), Finset.sum_mul, g.sym (rt g r) (simpleVec a)]
    apply Finset.sum_le_sum
    intro b hb
    rcases (hp b).eq_or_lt with h0 | hpos
    · simp [← h0]
    exact mul_le_mul_of_nonneg_left (hmax b (Finset.mem_filter.mpr ⟨hb, hpos⟩)) (hp b)
  refine ⟨a, (Finset.mem_filter.mp ha).2, ?_, h⟩
  by_contra! h0
  have hz := mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => hp i)) h0
  linarith

private theorem rt_down (g : Geom cs) {r : W} (hr : Wall cs r)
    (ns : ∀ a, r ≠ cs.simple a) :
    ∃ a, 0 < rt g r a ∧ 0 < g.F (rt g r) (simpleVec a) ∧
      htSq g (cs.simple a * r * (cs.simple a)⁻¹) + 1 ≤ htSq g r := by
  obtain ⟨a, ha, hp, hm⟩ := pair_max g hr
  refine ⟨a, ha, hp, ?_⟩
  let y := cs.simple a * r * (cs.simple a)⁻¹
  have h : (∑ b, rt g y b) = (∑ b, rt g r b) - 2 * g.F (rt g r) (simpleVec a) := by
    rw [show rt g y = _ from (rt_shift g a hr (ns a)).symm, g.reflect]
    simp [Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply, sv_apply]
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => (rt_prop g (wall_conj cs (cs.simple a) hr)).1 i)
  change 0 ≤ ∑ b, rt g y b at hn
  change (∑ b, rt g y b) ^ 2 + 1 ≤ (∑ b, rt g r b) ^ 2
  rw [h] at hn ⊢
  nlinarith [mul_nonneg hp.le hn]

private theorem bounded_roots (g : Geom cs) (n : ℕ) :
    {r | Wall cs r ∧ htSq g r ≤ (n : ℝ)}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_range cs.simple).subset
    intro r hr
    by_contra h
    obtain ⟨a, _, _, hm⟩ := rt_down g hr.1 (fun b e => h ⟨b, e.symm⟩)
    have he := hr.2
    simp only [Nat.cast_zero] at he
    unfold htSq at hm he
    nlinarith [sq_nonneg (∑ b, rt g (cs.simple a * r * (cs.simple a)⁻¹) b)]
  | succ n ih =>
    let f : B × W → W := fun p => cs.simple p.1 * p.2 * (cs.simple p.1)⁻¹
    apply ((Set.finite_range cs.simple).union ((Set.finite_univ.prod ih).image f)).subset
    rintro r ⟨hr, le⟩
    by_cases hs : ∃ a, r = cs.simple a
    · obtain ⟨a, rfl⟩ := hs
      exact Or.inl (Set.mem_range_self a)
    push Not at hs
    obtain ⟨a, _, _, hm⟩ := rt_down g hr hs
    rw [Nat.cast_succ] at le
    refine Or.inr ⟨(a, cs.simple a * r * (cs.simple a)⁻¹),
      ⟨Set.mem_univ _, wall_conj cs _ hr, by linarith⟩, ?_⟩
    dsimp only [f]
    rw [← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul, mul_assoc,
      ← mul_inv_rev, cs.simple_mul_simple_self, inv_one, mul_one]

private theorem rt_heights (g : Geom cs) (H : ℝ) :
    {r | Wall cs r ∧ ∑ b, rt g r b ≤ H}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge (H ^ 2)
  apply (bounded_roots g n).subset
  rintro r ⟨hr, h⟩
  exact ⟨hr, (pow_le_pow_left₀
    (Finset.sum_nonneg (fun i _ => (rt_prop g hr).1 i)) h 2).trans hn⟩

private theorem root_ind (g : Geom cs) (P : W → Prop)
    (base : ∀ a, P (cs.simple a))
    (step : ∀ r, Wall cs r → ∀ a, r ≠ cs.simple a → 0 < rt g r a →
      0 < g.F (rt g r) (simpleVec a) → P (cs.simple a * r * (cs.simple a)⁻¹) → P r)
    (r : W) (hr : Wall cs r) : P r := by
  obtain ⟨n, hn⟩ := exists_nat_ge (htSq g r)
  induction n generalizing r with
  | zero =>
    by_cases hs : ∃ a, r = cs.simple a
    · obtain ⟨a, rfl⟩ := hs; exact base a
    push Not at hs
    obtain ⟨a, _, _, hm⟩ := rt_down g hr hs
    rw [Nat.cast_zero] at hn
    unfold htSq at hm hn
    nlinarith [sq_nonneg (∑ b, rt g (cs.simple a * r * (cs.simple a)⁻¹) b)]
  | succ n ih =>
    by_cases hs : ∃ a, r = cs.simple a
    · obtain ⟨a, rfl⟩ := hs; exact base a
    push Not at hs
    obtain ⟨a, ha, hp, hm⟩ := rt_down g hr hs
    rw [Nat.cast_succ] at hn
    exact step r hr a (hs a) ha hp (ih _ (wall_conj cs _ hr) (by linarith))

private theorem rt_support (g : Geom cs) (r : W) (hr : Wall cs r) (T : Finset B) :
    r ∈ Par cs T ↔ ∀ b, b ∉ T → rt g r b = 0 := by
  refine ⟨fun h _ hb => rt_sup_one g hr h hb, ?_⟩
  refine root_ind g (fun t => (∀ b, b ∉ T → rt g t b = 0) → t ∈ Par cs T) ?_ ?_ r hr
  · intro a
    intro h
    apply simple_in_par
    by_contra ha
    have := h a ha
    simp [rt_simple, sv_apply] at this
  · intro r hr a ne ha _ ih
    intro h
    have ha' : a ∈ T := Classical.byContradiction fun hn => ha.ne' (h a hn)
    have hs := simple_in_par cs ha'
    have ht := ih fun b hb => by
      rw [← rt_shift g a hr ne, act_other g (show b ≠ a from fun e => hb (e ▸ ha')), h b hb]
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      (Par cs T).mul_mem ((Par cs T).inv_mem hs) ((Par cs T).mul_mem ht hs)

private theorem rt_connected (g : Geom cs) (r : W) (hr : Wall cs r) (T : Finset B) :
    (∃ b ∈ T, rt g r b ≠ 0) → (∃ c, c ∉ T ∧ rt g r c ≠ 0) →
    ∃ b ∈ T, ∃ c, c ∉ T ∧ rt g r b ≠ 0 ∧ rt g r c ≠ 0 ∧
      g.F (simpleVec b) (simpleVec c) ≠ 0 := by
  refine root_ind g (fun t =>
    (∃ b ∈ T, rt g t b ≠ 0) → (∃ c, c ∉ T ∧ rt g t c ≠ 0) →
    ∃ b ∈ T, ∃ c, c ∉ T ∧ rt g t b ≠ 0 ∧ rt g t c ≠ 0 ∧
      g.F (simpleVec b) (simpleVec c) ≠ 0) ?_ ?_ r hr
  · intro a
    simp only [rt_simple, sv_apply]
    rintro ⟨b, hb, eb⟩ ⟨c, hc, ec⟩
    have he : b = a := Classical.byContradiction fun h => eb (if_neg h)
    have hf : c = a := Classical.byContradiction fun h => ec (if_neg h)
    exact False.elim (hc (hf.symm ▸ he ▸ hb))
  · intro r hr a ne ha hp ih
    let y := cs.simple a * r * (cs.simple a)⁻¹
    have hy := wall_conj cs (cs.simple a) hr
    have same (i : B) (hi : i ≠ a) : rt g y i = rt g r i := by
      dsimp only [y]
      rw [← rt_shift g a hr ne, act_other g hi]
    have incl (i : B) (hi : rt g y i ≠ 0) : rt g r i ≠ 0 := by
      by_cases h : i = a
      · exact h.symm ▸ ha.ne'
      rw [same i h] at hi
      exact hi
    have neg : g.F (rt g y) (simpleVec a) < 0 := by
      dsimp only [y]
      rw [← rt_shift g a hr ne, act_pull, cs.inv_simple, act_self, map_neg]
      exact neg_neg_of_pos hp
    have edge : ∃ i, i ≠ a ∧ rt g y i ≠ 0 ∧ g.F (simpleVec i) (simpleVec a) ≠ 0 := by
      by_contra! h
      apply neg.not_ge
      rw [← rf_sum]
      apply Finset.sum_nonneg
      intro i _
      by_cases e : i = a
      · rw [e, g.diag, mul_one]; exact (rt_prop g hy).1 _
      by_cases hz : rt g y i = 0
      · rw [hz, zero_mul]
      rw [h i e hz, mul_zero]
    obtain ⟨i, _, hi, hei⟩ := edge
    rintro ⟨b, hb, pb⟩ ⟨c, hc, pc⟩
    by_contra hef
    have iff : i ∈ T ↔ a ∈ T := by
      constructor
      · exact fun u => Classical.byContradiction fun v => hef ⟨i, u, a, v, incl i hi, ha.ne', hei⟩
      · exact fun v => Classical.byContradiction fun u => hef ⟨a, v, i, u, ha.ne', incl i hi,
          fun e => hei ((g.sym (simpleVec i) (simpleVec a)).trans e)⟩
    have h1 : ∃ b ∈ T, rt g y b ≠ 0 := by
      by_cases e : b = a
      · exact ⟨i, iff.mpr (e ▸ hb), hi⟩
      · exact ⟨b, hb, by rwa [same b e]⟩
    have h2 : ∃ c, c ∉ T ∧ rt g y c ≠ 0 := by
      by_cases e : c = a
      · exact ⟨i, iff.not.mpr (e ▸ hc), hi⟩
      · exact ⟨c, hc, by rwa [same c e]⟩
    obtain ⟨j, hj, k, hk, nj, nk, hjk⟩ := ih h1 h2
    exact hef ⟨j, hj, k, hk, incl j nj, incl k nk, hjk⟩

private noncomputable def ang (m : ℕ) := Real.pi / (m : ℝ)
private noncomputable def sn (m k : ℕ) : ℝ :=
  if m = 0 then (k : ℝ) else Real.sin (k * ang m) / Real.sin (ang m)

private theorem ang_le {m : ℕ} (hm : 2 ≤ m) : 0 < ang m ∧ ang m ≤ Real.pi / 2 := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨div_pos Real.pi_pos (by linarith),
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h⟩

private theorem sn_zero (m : ℕ) : sn m 0 = 0 := by simp [sn]

private theorem sn_one {m : ℕ} (hm : m = 0 ∨ 2 ≤ m) : sn m 1 = 1 := by
  rcases hm with rfl | h
  · simp [sn]
  have a := ang_le h
  have p := Real.sin_pos_of_pos_of_lt_pi a.1 (by linarith [a.2, Real.pi_pos])
  simp [sn, show m ≠ 0 by omega, p.ne']

private theorem sn_nonneg (m k : ℕ) (hm : m = 0 ∨ k ≤ m) : 0 ≤ sn m k := by
  by_cases h : m = 0
  · simp [sn, h]
  have hp : (0 : ℝ) ≤ ang m := by unfold ang; positivity
  have e : (m : ℝ) * ang m = Real.pi := mul_div_cancel₀ _ (show (m : ℝ) ≠ 0 by exact_mod_cast h)
  have l : (k : ℝ) * ang m ≤ Real.pi := by
    rw [← e]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm.resolve_left h) hp
  have l' : ang m ≤ Real.pi := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    nlinarith
  rw [sn, if_neg h]
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) l)
    (Real.sin_nonneg_of_nonneg_of_le_pi hp l')

private theorem sn_rec (m k : ℕ) : sn m (k + 2) =
    2 * Real.cos (ang m) * sn m (k + 1) - sn m k := by
  by_cases h : m = 0
  · simp [h, sn, ang]; ring
  simp only [sn, if_neg h, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have e := Real.sin_sub (((k : ℝ) + 1) * ang m) (ang m)
  rw [show ((k : ℝ) + 1) * ang m - ang m = k * ang m by ring] at e
  rw [show ((k : ℝ) + 2) * ang m = (k + 1) * ang m + ang m by ring,
    Real.sin_add, e]
  ring

private theorem sn_end {m : ℕ} (hm : 2 ≤ m) : sn m m = 0 ∧ sn m (m - 1) = 1 := by
  have a := ang_le hm
  have h : m ≠ 0 := by omega
  have e : (m : ℝ) * ang m = Real.pi := mul_div_cancel₀ _ (show (m : ℝ) ≠ 0 by exact_mod_cast h)
  have p := Real.sin_pos_of_pos_of_lt_pi a.1 (by linarith [a.2, Real.pi_pos])
  simp only [sn, if_neg h, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one, sub_mul,
    e, Real.sin_pi, zero_div, one_mul, Real.sin_pi_sub, div_self p.ne', and_self]

private noncomputable def rfMatrix (M : CoxeterMatrix B) (a b : B) :=
  if a = b then (1 : ℝ) else -Real.cos (ang (M a b))

private noncomputable def rfForm (M : CoxeterMatrix B) : RFForm B :=
  LinearMap.mk₂ ℝ (fun u v => ∑ i, ∑ j, u i * v j * rfMatrix M i j)
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_assoc])
    (by intros; simp [mul_add, add_mul, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_left_comm, mul_assoc])

private theorem form_on (M : CoxeterMatrix B) (a b : B) :
    rfForm M (simpleVec a) (simpleVec b) = rfMatrix M a b := by
  change (∑ i, ∑ j, simpleVec a i * simpleVec b j * rfMatrix M i j) = _
  simp [sv_apply, ite_mul, mul_ite, Finset.sum_ite_irrel]

private theorem form_diag (M : CoxeterMatrix B) (a : B) :
    rfForm M (simpleVec a) (simpleVec a) = 1 := by simp [form_on, rfMatrix]

private theorem form_sym (M : CoxeterMatrix B) (u v : B → ℝ) : rfForm M u v = rfForm M v u := by
  change (∑ i, ∑ j, u i * v j * rfMatrix M i j) = ∑ j, ∑ i, v j * u i * rfMatrix M j i
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (u j), show rfMatrix M j i = rfMatrix M i j by
    simp only [rfMatrix, eq_comm (a := j) (b := i), M.symmetric j i]]

private noncomputable def reflAt (M : CoxeterMatrix B) (a : B) : Module.End ℝ (B → ℝ) where
  toFun u := u - (2 * rfForm M u (simpleVec a)) • simpleVec a
  map_add' u v := by
    simp only [map_add, LinearMap.add_apply, mul_add, add_smul]
    abel
  map_smul' c u := by
    simp [map_smul, mul_left_comm, smul_sub, smul_smul]

private theorem refl_eval (M : CoxeterMatrix B) (a : B) (u : B → ℝ) :
    reflAt M a u = u - (2 * rfForm M u (simpleVec a)) • simpleVec a := rfl

private theorem refl_inv (M : CoxeterMatrix B) (a : B) :
    reflAt M a * reflAt M a = 1 := by
  apply LinearMap.ext
  intro u
  change reflAt M a (reflAt M a u) = u
  simp only [refl_eval, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, form_diag]
  module

private theorem refl_iso (M : CoxeterMatrix B) (a : B) (u v : B → ℝ) :
    rfForm M (reflAt M a u) (reflAt M a v) = rfForm M u v := by
  simp only [refl_eval, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, form_diag, form_sym M (simpleVec a) v]
  ring

private def altL {X : Type} (a b : X) : ℕ → List X
  | 0 => []
  | n+1 => a :: altL b a n

private def altNext {X : Type} (a b : X) : ℕ → X
  | 0 => a
  | n+1 => altNext b a n

private theorem alt_eq {X : Type} (a b : X) (n : ℕ) :
    altL a b (n+1) = altL a b n ++ [altNext a b n] := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons a) (ih b a)

private theorem alt_len {X : Type} (a b : X) (n : ℕ) : (altL a b n).length = n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp [altL, ih]

private def altP {X Y : Type} [Monoid Y] (f : X → Y) (a b : X) (n : ℕ) :=
  ((altL a b n).map f).prod

private theorem alt_step {X Y : Type} [Monoid Y] (f : X → Y) (a b : X) (n : ℕ) :
    altP f a b (n+1) = f a * altP f b a n := by simp [altP, altL]

private theorem alt_end {X Y : Type} [Monoid Y] (f : X → Y) (a b : X) (n : ℕ) :
    altP f a b (n+1) = altP f a b n * f (altNext a b n) := by simp [altP, alt_eq]

private theorem alt_coeff (M : CoxeterMatrix B) (a b : B) (hne : a ≠ b)
    (hm : M a b = 0 ∨ 2 ≤ M a b) (n : ℕ) :
    altP (reflAt M) a b n (simpleVec (altNext a b n)) =
      sn (M a b) (n+1) • simpleVec a + sn (M a b) n • simpleVec b := by
  induction n generalizing a b with
  | zero =>
    change simpleVec a = _
    rw [sn_one hm, sn_zero, one_smul, zero_smul, add_zero]
  | succ n ih =>
    rw [alt_step, altNext, Module.End.mul_apply, ih b a hne.symm (by rwa [M.symmetric b a]),
      M.symmetric b a, refl_eval]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, form_diag, form_on M b a, rfMatrix, if_neg hne.symm, M.symmetric b a,
      sn_rec (M a b) n]
    module

private theorem alt_iso (M : CoxeterMatrix B) (a b : B) (n : ℕ) (u v : B → ℝ) :
    rfForm M (altP (reflAt M) a b n u) (altP (reflAt M) a b n v) = rfForm M u v := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [alt_step, Module.End.mul_apply, Module.End.mul_apply, refl_iso, ih]

private theorem alt_braid (M : CoxeterMatrix B) (a b : B) (hne : a ≠ b)
    (hm : 2 ≤ M a b) : altP (reflAt M) a b (M a b) = altP (reflAt M) b a (M a b) := by
  let k := M a b - 1
  have ke : k + 1 = M a b := Nat.sub_add_cancel (by omega)
  have h := alt_coeff M a b hne (Or.inr hm) k
  rw [ke, (sn_end hm).1, show sn (M a b) k = 1 from (sn_end hm).2, zero_smul,
    one_smul, zero_add] at h
  rw [← ke, alt_end, alt_step]
  apply LinearMap.ext
  intro u
  rw [Module.End.mul_apply, Module.End.mul_apply, refl_eval, map_sub, map_smul, h, refl_eval]
  have e := alt_iso M a b k u (simpleVec (altNext a b k))
  rw [h] at e
  rw [e]

private theorem alt_pow {X Y : Type} [Monoid Y] (f : X → Y) (a b : X) (n : ℕ) :
    (f a * f b) ^ n = altP f a b n * (((altL b a n).map f).reverse.prod) := by
  induction n generalizing a b with
  | zero => simp [altP, altL]
  | succ n ih =>
    rw [alt_step, show altL b a (n+1) = b :: altL a b n from rfl, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, ← mul_assoc, mul_assoc (f a), ← ih b a]
    have h : SemiconjBy (f a) (f b * f a) (f a * f b) := (mul_assoc _ _ _).symm
    have e : f a * (f b * f a)^n = (f a * f b)^n * f a := h.pow_right n
    rw [e, mul_assoc, ← pow_succ]

private theorem alt_rev_cancel {X Y : Type} [Monoid Y] (f : X → Y) (h : ∀ x, f x * f x = 1)
    (u : List X) : (u.map f).prod * (u.map f).reverse.prod = 1 := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      ← mul_assoc, mul_assoc (f a), ih, mul_one, h]

private theorem alt_rel (M : CoxeterMatrix B) (a b : B)
    (hm : a ≠ b → M a b ≠ 0 → 2 ≤ M a b) : (reflAt M a * reflAt M b) ^ M a b = 1 := by
  by_cases h : a = b
  · subst b; rw [refl_inv, one_pow]
  by_cases hz : M a b = 0
  · rw [hz, pow_zero]
  rw [alt_pow, alt_braid M a b h (hm h hz)]
  exact alt_rev_cancel _ (refl_inv M) _

private theorem alt_prod_eq (cs : CoxeterSystem M W) (a b : B)
    (h : (cs.simple a * cs.simple b) ^ M a b = 1) :
    cs.wordProd (altL a b (M a b)) = cs.wordProd (altL b a (M a b)) := by
  rw [alt_pow] at h
  have hh := alt_rev_cancel cs.simple cs.simple_mul_simple_self (altL b a (M a b))
  exact mul_right_cancel (h.trans hh.symm)

private theorem alt_bound (cs : CoxeterSystem M W) (a b : B) (p : List B) (k : ℕ)
    (h : (cs.simple a * cs.simple b) ^ M a b = 1)
    (hr : Reduced cs (altL a b (k + 1) ++ p)) : k < M a b ∨ M a b = 0 := by
  by_cases l : k < M a b
  · exact Or.inl l
  right
  by_contra hz
  have e := alt_prod_eq cs a b h
  have tail (d : ℕ) : ∃ u, altL a b (M a b + 1 + d) = altL a b (M a b + 1) ++ u := by
    induction d with
    | zero => exact ⟨[], by simp⟩
    | succ d ih =>
      obtain ⟨u, eu⟩ := ih
      refine ⟨u ++ [altNext a b (M a b + 1 + d)], ?_⟩
      change altL a b (M a b + 1 + d + 1) = _
      rw [alt_eq a b (M a b + 1 + d), eu, List.append_assoc]
  obtain ⟨u, hu⟩ := tail (k - M a b)
  rw [show M a b + 1 + (k - M a b) = k + 1 by omega] at hu
  change altL a b (k+1) = (a :: altL b a (M a b)) ++ u at hu
  rw [hu, List.append_assoc] at hr
  have ed : cs.wordProd (a :: altL b a (M a b)) = cs.wordProd (altL b a (M a b - 1)) := by
    rw [CoxeterSystem.wordProd_cons, ← e]
    have em : altL a b (M a b) = a :: altL b a (M a b - 1) :=
      congrArg (altL a b) (Nat.sub_add_cancel (show 1 ≤ M a b by omega)).symm
    rw [em, CoxeterSystem.wordProd_cons, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have := hr (altL b a (M a b - 1) ++ (u ++ p)) (by
    simp only [CoxeterSystem.wordProd_append, ed])
  simp only [List.length_append, List.length_cons, alt_len] at this
  omega

private theorem alt_act (cs : CoxeterSystem M W) (A : W →* Module.End ℝ (B → ℝ))
    (hs : ∀ a, A (cs.simple a) = reflAt M a) (a b : B) (n : ℕ) :
    A (cs.wordProd (altL a b n)) = altP (reflAt M) a b n := by
  induction n generalizing a b with
  | zero => rw [altL, CoxeterSystem.wordProd_nil, map_one]; rfl
  | succ n ih => rw [alt_step, altL, CoxeterSystem.wordProd_cons, map_mul, hs, ih]

private theorem alt_inv (cs : CoxeterSystem M W) (a b : B) (n : ℕ) :
    (cs.wordProd (altL (altNext a b n) (altNext b a n) n))⁻¹ =
      cs.wordProd (altL b a n) := by
  induction n generalizing a b with
  | zero => simp [altL, CoxeterSystem.wordProd_nil]
  | succ n ih =>
    have h : altNext (altNext b a n) (altNext a b n) n = b := by
      suffices ∀ c d : B, altNext (altNext c d n) (altNext d c n) n = c from this b a
      clear ih
      induction n with
      | zero => intros; rfl
      | succ k hk => intro c d; simp only [altNext]; exact hk c d
    rw [altNext, altNext, alt_eq, h, CoxeterSystem.wordProd_append, mul_inv_rev,
      ih b a, show altL b a (n+1) = b :: altL a b n from rfl, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_nil, mul_one, cs.inv_simple]

private theorem flip_red (cs : CoxeterSystem M W) (u : List B) (a : B)
    (hu : Reduced cs u) (ha : cs.simple a ∈ crossed cs u) :
    ∃ v : List B, Reduced cs (a :: v) ∧ cs.wordProd (a :: v) = cs.wordProd u ∧
      v.length + 1 = u.length := by
  obtain ⟨v, _, hv, ev⟩ := delete_step cs ha
  have e : cs.wordProd (a :: v) = cs.wordProd u := by
    rw [CoxeterSystem.wordProd_cons, ev, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  exact ⟨v, fun w ew => hv.le.trans (hu w (ew.trans e)), e, hv⟩

private theorem ascent_alt (cs : CoxeterSystem M W) [pc : Pres cs] (A : W →* Module.End ℝ (B → ℝ))
    (hs : ∀ a, A (cs.simple a) = reflAt M a)
    (hm : ∀ a b, a ≠ b → M a b = 0 ∨ 2 ≤ M a b)
    (hr : ∀ a b, (cs.simple a * cs.simple b) ^ M a b = 1)
    (u : List B) (a : B) (hu : Reduced cs (a :: u)) :
    ∀ i, 0 ≤ A (cs.wordProd u)⁻¹ (simpleVec a) i := by
  suffices aux : ∀ n : ℕ, ∀ (v : List B) (b : B), v.length = n → Reduced cs (b :: v) →
      ∀ i, 0 ≤ A (cs.wordProd v)⁻¹ (simpleVec b) i from aux _ u a rfl hu
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v b lv hv
    cases v with
    | nil =>
      rw [CoxeterSystem.wordProd_nil, inv_one, map_one]
      intro i
      change 0 ≤ simpleVec b i
      rw [sv_apply]; split <;> norm_num
    | cons d v =>
      have ne : b ≠ d := by
        intro h
        subst b
        exact red_excludes cs hv ((cross_cons cs d v _).mpr (.inl rfl))
      have aux (l : ℕ) (p : List B) (k : ℕ) (hl : p.length = l)
          (ht : p.length + (k+1) = n) (hp : Reduced cs (altL b d (k+2) ++ p)) :
          ∀ i, 0 ≤ A (cs.wordProd (altL d b (k+1) ++ p))⁻¹ (simpleVec b) i := by
        induction l using Nat.strong_induction_on generalizing p k with
        | h l il =>
          let s := altNext b d (k+1)
          let t := altNext d b (k+1)
          have last : altL b d (k+2) = altL b d (k+1) ++ [s] := alt_eq _ _ _
          have rps : Reduced cs (s :: p) := by
            rw [last, List.append_assoc, List.singleton_append] at hp
            intro v' ev'
            have h := hp (altL b d (k+1) ++ v') (by
              simp only [CoxeterSystem.wordProd_append, ev'])
            simpa only [List.length_append, Nat.add_le_add_iff_left] using h
          by_cases h : cs.simple t ∈ crossed cs p
          · obtain ⟨z, _, ez, lz⟩ := flip_red cs p t (red_tail cs rps) h
            have et : altNext b d (k+2) = t := rfl
            have hp' : Reduced cs (altL b d ((k+1)+2) ++ z) := by
              rw [alt_eq b d (k+2), et, List.append_assoc, List.singleton_append]
              intro w ew
              rw [CoxeterSystem.wordProd_append, ez, ← CoxeterSystem.wordProd_append] at ew
              simpa only [List.length_append, List.length_cons, lz] using hp w ew
            have ret := il z.length (by omega) z (k+1) rfl (by omega) hp'
            rw [alt_eq d b (k+1), List.append_assoc, List.singleton_append,
              CoxeterSystem.wordProd_append, ez, ← CoxeterSystem.wordProd_append] at ret
            exact ret
          have rpt := red_prepend cs (red_tail cs rps) h
          have e : (s = b ∧ t = d) ∨ (s = d ∧ t = b) := by
            suffices q : ∀ (j : ℕ) (c f : B),
                (altNext c f j = c ∧ altNext f c j = f) ∨
                (altNext c f j = f ∧ altNext f c j = c) from q (k+1) b d
            intro j
            induction j with
            | zero => intro c f; exact .inl ⟨rfl, rfl⟩
            | succ j ij =>
              intro c f
              rcases ij f c with hh | hh
              · exact .inr hh
              · exact .inl hh
          have st : s ≠ t := by rcases e with ⟨hs', ht'⟩ | ⟨hs', ht'⟩ <;> grind
          have me : M s t = M b d := by
            rcases e with ⟨h1,h2⟩ | ⟨h1,h2⟩
            · rw [h1,h2]
            · rw [h1,h2,M.symmetric]
          have kbound := alt_bound cs b d p (k+1) (hr b d) hp
          have es : altNext s t (k+1) = b := by
            suffices ∀ j (c f : B), altNext (altNext c f j) (altNext f c j) j = c from
              this (k+1) b d
            intro j
            induction j with
            | zero => intros; rfl
            | succ j ij => intro c f; simp only [altNext]; exact ij c f
          have ea := alt_inv cs b d (k+1)
          rw [CoxeterSystem.wordProd_append, mul_inv_rev, ← ea, inv_inv, map_mul,
            alt_act cs A hs, Module.End.mul_apply]
          have co := alt_coeff M s t st (hm s t st) (k+1)
          rw [es, me] at co
          rw [co, map_add, map_smul, map_smul]
          intro i
          exact add_nonneg (mul_nonneg (sn_nonneg _ _ (by omega))
            (ih p.length (by omega) p s rfl rps i)) (mul_nonneg (sn_nonneg _ _ (by omega))
            (ih p.length (by omega) p t rfl rpt i))
      exact aux v.length v 0 rfl lv hv

private theorem geom_exists (cs : CoxeterSystem M W) [pc : Pres cs] :
    Nonempty (Geom cs) := by
  obtain ⟨A, hs⟩ := pc.extend (reflAt M) (fun a b => alt_rel M a b fun ne nz =>
    (pc.large a b ne).resolve_left nz)
  refine ⟨rfForm M, form_sym M, form_diag M, ?_, A, ?_, ?_, ?_⟩
  · intro a b ne
    rw [form_on, rfMatrix, if_neg ne, neg_nonpos]
    rcases pc.large a b ne with h | h
    · simp [h, ang]
    have p := ang_le h
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [p.1, Real.pi_pos], p.2⟩
  · intro a u; rw [hs]; rfl
  · intro x u v
    obtain ⟨w, rfl⟩ := cs.wordProd_surjective x
    induction w with
    | nil => rw [CoxeterSystem.wordProd_nil, map_one]; rfl
    | cons a w ih =>
      rw [CoxeterSystem.wordProd_cons, map_mul, hs, Module.End.mul_apply,
        Module.End.mul_apply, refl_iso, ih]
  · intro x b hx
    obtain ⟨w, hw⟩ := cs.wordProd_surjective x⁻¹
    obtain ⟨u, _, hu, eu⟩ := red_sublist cs w
    rw [← hw, ← eu, side_step cs hu] at hx
    simpa only [eu, hw, inv_inv] using
      ascent_alt cs A hs pc.large pc.rel u b (red_prepend cs hu hx)

private theorem use_pres (cs : CoxeterSystem M W) : Pres cs := by
  refine ⟨cs.simple_mul_simple_pow, ?_, M.symmetric, ?_⟩
  · intro a b h
    have := M.off_diagonal a b h
    omega
  · intro Y m f hf
    exact ⟨cs.lift ⟨f, hf⟩, cs.lift_apply_simple hf⟩

private noncomputable def height (B : Type) [Fintype B] : (B → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, LinearMap.proj i

private theorem height_eq (v : B → ℝ) : height B v = ∑ b, v b := by
  simp [height, LinearMap.sum_apply]

private theorem height_pos (g : Geom cs) {r : W} (hr : Wall cs r) : 0 < height B (rt g r) := by
  obtain ⟨hp, hn, _⟩ := rt_prop g hr
  obtain ⟨i, hi⟩ := norm_pos g hp hn
  rw [height_eq]
  exact Finset.sum_pos' (fun b _ => hp b) ⟨i, Finset.mem_univ _, hi⟩

private noncomputable def evH (g : Geom cs) (x : W) : (B → ℝ) →ₗ[ℝ] ℝ :=
  (height B).comp (g.A x)

private theorem ev_mul (g : Geom cs) (x y : W) (v : B → ℝ) :
    evH g (x * y) v = evH g x (g.A y v) := by
  simp only [evH, LinearMap.comp_apply, act_mul]

private theorem ev_sign (g : Geom cs) {r : W} (hr : Wall cs r) (x : W) :
    (side cs r x ↔ evH g x⁻¹ (rt g r) < 0) ∧
    (¬side cs r x ↔ 0 < evH g x⁻¹ (rt g r)) := by
  have hw := wall_conj cs x⁻¹ hr
  rw [inv_inv] at hw
  have hp := height_pos g hw
  simp only [evH, LinearMap.comp_apply, sign_exact g x r hr]
  split <;> simp_all [hp.not_gt, hp.not_ge]

private theorem ev_ne (g : Geom cs) {r : W} (hr : Wall cs r) (x : W) :
    evH g x (rt g r) ≠ 0 := by
  have h := ev_sign g hr x⁻¹
  rw [inv_inv] at h
  exact (em (side cs r x⁻¹)).elim (fun a => (h.1.mp a).ne) (fun a => (h.2.mp a).ne')

private theorem ev_flip (g : Geom cs) {r : W} (hr : Wall cs r) (x : W) (v : B → ℝ) :
    evH g (x * r) v = evH g x v - 2 * g.F v (rt g r) * evH g x (rt g r) := by
  rw [ev_mul, (rt_prop g hr).2.2, map_sub, map_smul, smul_eq_mul]

private theorem ev_neg (g : Geom cs) {r : W} (hr : Wall cs r) (x : W) :
    evH g (x * r) (rt g r) = -evH g x (rt g r) := by
  rw [ev_flip g hr, (rt_prop g hr).2.1]; ring

private theorem ev_bad (g : Geom cs) (x : W) :
    {r | Wall cs r ∧ evH g x (rt g r) ≤ 0}.Finite := by
  obtain ⟨u, eu⟩ := cs.wordProd_surjective x⁻¹
  obtain ⟨v, _, hv, ev⟩ := red_sublist cs u
  have fin : (crossed cs v).Finite := (steps cs v).finite_toSet
  apply fin.subset
  rintro r ⟨hr, h⟩
  rw [← side_step cs hv, ev, eu, (ev_sign g hr _).1, inv_inv]
  exact h.lt_of_ne (ev_ne g hr x)

private theorem ev_bounded (g : Geom cs) {r : W} (hr : Wall cs r) (C : ℝ) :
    {z : ℝ | |z| ≤ C ∧ ∃ x, z = evH g x (rt g r)}.Finite := by
  let f := fun t => height B (rt g t)
  apply (((rt_heights g C).image f).union ((rt_heights g C).image fun t => -f t)).subset
  rintro z ⟨hz, x, rfl⟩
  change |height B (g.A x (rt g r))| ≤ C at hz
  change height B (g.A x (rt g r)) ∈ _
  rcases rt_conj g x hr with he | he
  · rw [he] at hz ⊢
    exact Or.inl ⟨_, ⟨wall_conj cs x hr, by rw [← height_eq]; exact (le_abs_self _).trans hz⟩, rfl⟩
  · rw [he, map_neg] at hz ⊢
    rw [abs_neg] at hz
    exact Or.inr ⟨_, ⟨wall_conj cs x hr, by rw [← height_eq]; exact (le_abs_self _).trans hz⟩, rfl⟩

private noncomputable def energy (z a b : ℝ) := a^2 + b^2 - 2*z*a*b

private theorem energy_cap (z K : ℝ) (hz : |z| < 1) :
    ∃ C, ∀ a b, energy z a b = K → |a| ≤ C ∧ |b| ≤ C := by
  have h : 0 < 1-z^2 := by nlinarith [abs_lt.mp hz |>.1, abs_lt.mp hz |>.2]
  refine ⟨Real.sqrt (K / (1-z^2)), ?_⟩
  intro a b e
  unfold energy at e
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ h]
    nlinarith [sq_nonneg (b-z*a)]
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ h]
    nlinarith [sq_nonneg (a-z*b)]

private theorem ev_orbit (g : Geom cs) {r t : W} (hr : Wall cs r) (ht : Wall cs t)
    (hz : |g.F (rt g r) (rt g t)| < 1) :
    ∃ S : Set W, S.Nonempty ∧ (∀ x ∈ S, x*r ∈ S) ∧ (∀ x ∈ S, x*t ∈ S) ∧
      ((fun x => (evH g x (rt g r), evH g x (rt g t))) '' S).Finite := by
  let z := g.F (rt g r) (rt g t)
  let K := energy z (evH g 1 (rt g r)) (evH g 1 (rt g t))
  let S := {x | energy z (evH g x (rt g r)) (evH g x (rt g t)) = K}
  refine ⟨S, ⟨1, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx
    unfold S at *
    simp only [Set.mem_setOf_eq, ev_neg g hr, ev_flip g hr, g.sym (rt g t) (rt g r)] at *
    rw [← hx]
    unfold energy z; ring
  · intro x hx
    unfold S at *
    simp only [Set.mem_setOf_eq, ev_neg g ht, ev_flip g ht] at *
    rw [← hx]
    unfold energy z; ring
  · obtain ⟨C, hc⟩ := energy_cap z K hz
    apply ((ev_bounded g hr C).prod (ev_bounded g ht C)).subset
    rintro p ⟨x, hx, rfl⟩
    exact ⟨⟨(hc _ _ hx).1, x, rfl⟩, ⟨(hc _ _ hx).2, x, rfl⟩⟩

private theorem meet_of_pair (g : Geom cs) {r t : W} (hr : Wall cs r) (ht : Wall cs t)
    (hz : |g.F (rt g r) (rt g t)| < 1) : meetWall cs r t := by
  classical
  intro i j
  obtain ⟨S, hn, sr, st, fin⟩ := ev_orbit g hr ht hz
  let c : ℝ := if i then 1 else -1
  let d : ℝ := if j then 1 else -1
  let f := fun p : ℝ × ℝ => c * p.1 + d * p.2
  have hne : fin.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨_, fin.mem_toFinset.mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨p, hp, minP⟩ := fin.toFinset.exists_min_image f hne
  obtain ⟨x, hx, rfl⟩ := fin.mem_toFinset.mp hp
  have h1 := minP _ (fin.mem_toFinset.mpr ⟨x*r, sr x hx, rfl⟩)
  have h2 := minP _ (fin.mem_toFinset.mpr ⟨x*t, st x hx, rfl⟩)
  dsimp only [f] at h1 h2
  rw [ev_neg g hr, ev_flip g hr, g.sym (rt g t) (rt g r)] at h1
  rw [ev_neg g ht, ev_flip g ht] at h2
  have e1 := ev_ne g hr x
  have e2 := ev_ne g ht x
  obtain ⟨hl,hu⟩ := abs_lt.mp hz
  refine ⟨x⁻¹, ?_, ?_⟩
  · rw [(ev_sign g hr _).1, inv_inv]
    rcases lt_or_gt_of_ne e1 with h | h
    · have hi : i := by
        by_contra hi
        by_cases hj : j <;> simp [c,d,hi,hj] at h1 <;>
          linarith only [h1, mul_pos_of_neg_of_neg h (sub_neg.mpr hu),
            mul_neg_of_neg_of_pos h (sub_pos.mpr hl)]
      exact iff_of_true h hi
    · have hi : ¬i := by
        intro hi
        by_cases hj : j <;> simp [c,d,hi,hj] at h1 <;>
          linarith only [h1, mul_neg_of_pos_of_neg h (sub_neg.mpr hu), mul_pos h (sub_pos.mpr hl)]
      exact iff_of_false h.not_gt hi
  · rw [(ev_sign g ht _).1, inv_inv]
    rcases lt_or_gt_of_ne e2 with h | h
    · have hj : j := by
        by_contra hj
        by_cases hi : i <;> simp [c,d,hi,hj] at h2 <;>
          linarith only [h2, mul_pos_of_neg_of_neg h (sub_neg.mpr hu),
            mul_neg_of_neg_of_pos h (sub_pos.mpr hl)]
      exact iff_of_true h hj
    · have hj : ¬j := by
        intro hj
        by_cases hi : i <;> simp [c,d,hi,hj] at h2 <;>
          linarith only [h2, mul_neg_of_pos_of_neg h (sub_neg.mpr hu), mul_pos h (sub_pos.mpr hl)]
      exact iff_of_false h.not_gt hj

private theorem ev_separating (g : Geom cs) {r : W} (hr : Wall cs r) (x y : W) :
    {z : ℝ | ∃ w : W, 0 < evH g (x*w) (rt g r) ∧ evH g (y*w) (rt g r) < 0 ∧
      z = evH g (x*w) (rt g r)}.Finite := by
  apply (((ev_bad g y).image (fun t => evH g x (rt g t))).union
    ((ev_bad g x).image fun t => -evH g x (rt g t))).subset
  rintro z ⟨w, hp, hn, rfl⟩
  rw [ev_mul] at hp hn ⊢
  rcases rt_conj g w hr with h | h
  · rw [h] at hn ⊢
    exact Or.inl ⟨_, ⟨wall_conj cs w hr, hn.le⟩, rfl⟩
  · rw [h, map_neg] at hp ⊢
    exact Or.inr ⟨_, ⟨wall_conj cs w hr, by linarith⟩, rfl⟩

private theorem grow_pair (z a b d : ℝ) (hd : d = 1 ∨ d = -1) (hz : 1 ≤ d*z)
    (ha : 0 < a) (hb : d*b < a) :
    a < -a - 2*z*(b - 2*z*a) ∧ d * (-(b - 2*z*a)) < -a - 2*z*(b - 2*z*a) := by
  have he : a < d * (-(b - 2*z*a)) := by nlinarith [mul_le_mul_of_nonneg_right hz ha.le]
  have hh := mul_le_mul_of_nonneg_right hz (ha.trans he).le
  rcases hd with rfl | rfl <;> constructor <;> linarith

private theorem pair_of_meet (g : Geom cs) {r t : W} (hr : Wall cs r) (ht : Wall cs t)
    (meet : meetWall cs r t) : |g.F (rt g r) (rt g t)| < 1 := by
  by_contra! h
  let z := g.F (rt g r) (rt g t)
  have ori : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 1 ≤ d*z := by
    change 1 ≤ |z| at h
    rcases le_total 0 z with h' | h'
    · rw [abs_of_nonneg h'] at h
      exact ⟨1, Or.inl rfl, by linarith⟩
    · rw [abs_of_nonpos h'] at h
      exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨d, hd, hz⟩ := ori
  obtain ⟨X, hx, hx'⟩ := meet False (d = 1)
  obtain ⟨Y, hy, hy'⟩ := meet True (d = -1)
  let x := X⁻¹
  let y := Y⁻¹
  let a := fun w => evH g w (rt g r)
  let b := fun w => evH g w (rt g t)
  have hxa : 0 < a x := (ev_sign g hr X).2.mp (fun h => hx.mp h)
  have hya : a y < 0 := (ev_sign g hr Y).1.mp (hy.mpr trivial)
  have hxb : d * b x < 0 := by
    rcases hd with h1 | h1
    · rw [h1, one_mul]; exact (ev_sign g ht X).1.mp (hx'.mpr h1)
    · rw [h1, neg_one_mul]
      exact neg_lt_zero.mpr ((ev_sign g ht X).2.mp fun h' => by linarith [hx'.mp h'])
  have hyb : 0 < d * b y := by
    rcases hd with h1 | h1
    · rw [h1, one_mul]
      exact (ev_sign g ht Y).2.mp fun h' => by linarith [hy'.mp h']
    · rw [h1, neg_one_mul]; exact neg_pos.mpr ((ev_sign g ht Y).1.mp (hy'.mpr h1))
  let S := {c : ℝ | ∃ w, 0 < a (x*w) ∧ a (y*w) < 0 ∧ d*b (x*w) < a (x*w) ∧
    a (y*w) < d*b (y*w) ∧ c = a (x*w)}
  have fin : S.Finite := (ev_separating g hr x y).subset (by
    rintro c ⟨w, i, j, _, _, e⟩; exact ⟨w, i, j, e⟩)
  have non : S.Nonempty := by
    refine ⟨a x, 1, ?_⟩
    rw [mul_one, mul_one]
    exact ⟨hxa, hya, hxb.trans hxa, hya.trans hyb, rfl⟩
  have hne : fin.toFinset.Nonempty := by
    obtain ⟨z, hz⟩ := non
    exact ⟨z, fin.mem_toFinset.mpr hz⟩
  obtain ⟨p, hp, maxP⟩ := fin.toFinset.exists_max_image id hne
  obtain ⟨w, ha, hb, hc, he, rfl⟩ := fin.mem_toFinset.mp hp
  have e1 (u : W) : a (u*r*t) = -a u - 2*z*(b u - 2*z*a u) := by
    dsimp only [a, b, z]
    rw [ev_flip g ht, ev_neg g hr, ev_flip g hr, g.sym (rt g t) (rt g r)]
  have e2 (u : W) : b (u*r*t) = -(b u - 2*z*a u) := by
    dsimp only [a,b,z]
    rw [ev_neg g ht, ev_flip g hr, g.sym (rt g t) (rt g r)]
  have h1 := grow_pair z _ _ d hd hz ha hc
  have h2 := grow_pair z (-(a (y*w))) (-(b (y*w))) d hd hz (by linarith) (by linarith)
  have hi : a (x*w*r*t) ∈ S := by
    refine ⟨w*r*t, ?_⟩
    rw [← mul_assoc x, ← mul_assoc x, ← mul_assoc y, ← mul_assoc y, e1, e1, e2, e2]
    exact ⟨ha.trans h1.1, by linarith [h2.1], h1.2, by linarith [h2.2], rfl⟩
  have hmax : a (x*w*r*t) ≤ a (x*w) := maxP _ (fin.mem_toFinset.mpr hi)
  rw [e1] at hmax
  exact h1.1.not_ge hmax

private def bad (g : Geom cs) (L : (B → ℝ) →ₗ[ℝ] ℝ) : Set W :=
  {r | Wall cs r ∧ L (rt g r) ≤ 0}

private theorem bad_mix (g : Geom cs) (L K : (B → ℝ) →ₗ[ℝ] ℝ) (u v : ℝ)
    (hl : (bad g L).Finite) (hk : (bad g K).Finite) (hu : 0 < u) (hv : 0 < v) :
    (bad g (u • L + v • K)).Finite := by
  apply (hl.union hk).subset
  rintro r ⟨hr, h⟩
  by_cases l : L (rt g r) ≤ 0
  · exact Or.inl ⟨hr, l⟩
  by_cases k : K (rt g r) ≤ 0
  · exact Or.inr ⟨hr, k⟩
  exact False.elim ((add_pos (mul_pos hu (not_le.mp l)) (mul_pos hv (not_le.mp k))).not_ge h)

private theorem meet_linear (g : Geom cs) {r t : W} (hr : Wall cs r) (ht : Wall cs t)
    (meet : meetWall cs r t) : ∃ L, (bad g L).Finite ∧ L (rt g r) = 0 ∧ L (rt g t) = 0 := by
  have half (j : Prop) : ∃ L, (bad g L).Finite ∧ L (rt g r) = 0 ∧
      (j → L (rt g t) < 0) ∧ (¬ j → 0 < L (rt g t)) := by
    obtain ⟨x, hx, hy⟩ := meet True j
    obtain ⟨y, ha, hb⟩ := meet False j
    have hn := (ev_sign g hr x).1.mp (hx.mpr trivial)
    have hp := (ev_sign g hr y).2.mp (fun a => ha.mp a)
    refine ⟨_, bad_mix g _ _ _ _ (ev_bad g x⁻¹) (ev_bad g y⁻¹) hp (neg_pos.mpr hn), ?_, ?_, ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    · intro h
      exact add_neg (mul_neg_of_pos_of_neg hp ((ev_sign g ht x).1.mp (hy.mpr h)))
        (mul_neg_of_pos_of_neg (neg_pos.mpr hn) ((ev_sign g ht y).1.mp (hb.mpr h)))
    · intro h
      exact add_pos (mul_pos hp ((ev_sign g ht x).2.mp fun e => h (hy.mp e)))
        (mul_pos (neg_pos.mpr hn) ((ev_sign g ht y).2.mp fun e => h (hb.mp e)))
  obtain ⟨L, hL, l, nl, _⟩ := half True
  obtain ⟨K, hK, k, _, pk⟩ := half False
  refine ⟨_, bad_mix g L K _ _ hL hK (pk id) (neg_pos.mpr (nl trivial)), ?_, ?_⟩
  · simp [l,k]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring

private def parWalls (cs : CoxeterSystem M W) (T : Finset B) : Set W :=
  {r | Wall cs r ∧ r ∈ Par cs T}

private noncomputable def angleSet (g : Geom cs) (T : Finset B) : Set ℝ := by
  classical
  exact if (parWalls cs T).Finite then
    (fun p : W × W => g.F (rt g p.1) (rt g p.2)) '' ((parWalls cs T) ×ˢ (parWalls cs T))
    else ∅

private theorem pair_translate (g : Geom cs) (r t : W) (hr : Wall cs r) (ht : Wall cs t)
    (L : (B → ℝ) →ₗ[ℝ] ℝ) (hl : (bad g L).Finite) (lr : L (rt g r) = 0)
    (lt : L (rt g t) = 0) :
    g.F (rt g r) (rt g t) ∈ ⋃ T, angleSet g T := by
  classical
  suffices h : ∀ n : ℕ, ∀ (r t : W) (L : (B → ℝ) →ₗ[ℝ] ℝ), Wall cs r → Wall cs t →
      (bad g L).Finite → (bad g L).ncard = n → L (rt g r) = 0 → L (rt g t) = 0 →
      g.F (rt g r) (rt g t) ∈ ⋃ T, angleSet g T from h _ r t L hr ht hl rfl lr lt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v P hu hv hf hn uh vh
    by_cases neg : ∃ a, P (simpleVec a) < 0
    · obtain ⟨a, ha⟩ := neg
      let c := fun z => cs.simple a * z * (cs.simple a)⁻¹
      have ca : c (cs.simple a) = cs.simple a := by dsimp only [c]; group
      have ci : Function.Injective c := fun _ _ e => mul_left_cancel (mul_right_cancel e)
      let Q := P.comp (g.A (cs.simple a))
      have sub : c '' bad g Q ⊆ bad g P := by
        rintro _ ⟨z, ⟨hz,hq⟩, rfl⟩
        refine ⟨wall_conj cs _ hz, ?_⟩
        by_cases e : z = cs.simple a
        · rw [e, ca, rt_simple]; exact ha.le
        exact (show P (rt g (cs.simple a * z * (cs.simple a)⁻¹)) ≤ 0 by
          rw [← rt_shift g a hz e]; exact hq)
      have miss : cs.simple a ∉ c '' bad g Q := by
        rintro ⟨z, ⟨_, hz⟩, eq⟩
        rw [ci (eq.trans ca.symm), rt_simple] at hz
        change P (g.A (cs.simple a) (simpleVec a)) ≤ 0 at hz
        rw [act_self, map_neg] at hz
        linarith
      have ht' : c '' bad g Q ⊂ bad g P :=
        ⟨sub, fun e => miss (e ⟨simple_wall cs a, by rw [rt_simple]; exact ha.le⟩)⟩
      have small := Set.ncard_lt_ncard ht' hf
      rw [Set.ncard_image_of_injective _ ci, hn] at small
      have newfin := (hf.subset sub).of_finite_image ci.injOn
      have aux (z : W) (hz : Wall cs z) (he : P (rt g z) = 0) :
          g.A (cs.simple a) (rt g z) = rt g (c z) ∧ Q (rt g (c z)) = 0 := by
        have e : z ≠ cs.simple a := by intro h; rw [h, rt_simple] at he; linarith
        have hs := rt_shift g a hz e
        refine ⟨hs, ?_⟩
        change P (g.A (cs.simple a) (rt g (cs.simple a * z * (cs.simple a)⁻¹))) = 0
        rw [← hs, ← act_mul, cs.simple_mul_simple_self, act_one, he]
      obtain ⟨eu, pu⟩ := aux u hu uh
      obtain ⟨ev, pv⟩ := aux v hv vh
      rw [← g.iso (cs.simple a), eu, ev]
      exact ih _ small (c u) (c v) Q (wall_conj cs _ hu) (wall_conj cs _ hv) newfin rfl pu pv
    · push Not at neg
      let T := Finset.univ.filter fun a => P (simpleVec a) = 0
      have aux (z : W) (hz : Wall cs z) : z ∈ Par cs T ↔ P (rt g z) = 0 := by
        have calcP : P (rt g z) = ∑ i, (rt g z i) * P (simpleVec i) := by
          conv => lhs; rw [← sv_sum (rt g z)]
          simp only [map_sum, map_smul, smul_eq_mul]
        rw [rt_support g z hz, calcP]
        constructor
        · intro h
          apply Finset.sum_eq_zero
          intro i _
          by_cases e : i ∈ T
          · rw [(Finset.mem_filter.mp e).2, mul_zero]
          · rw [h i e, zero_mul]
        · intro h i hi
          have he := (Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ => mul_nonneg ((rt_prop g hz).1 j) (neg j))).mp h i (Finset.mem_univ _)
          exact (mul_eq_zero.mp he).resolve_right
            (fun hh => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
      have ht' : (parWalls cs T).Finite :=
        hf.subset (fun z h => ⟨h.1, ((aux z h.1).mp h.2).le⟩)
      apply Set.mem_iUnion.mpr
      refine ⟨T, ?_⟩
      rw [angleSet, if_pos ht']
      exact ⟨(u,v), ⟨⟨hu, (aux u hu).mpr uh⟩, ⟨hv, (aux v hv).mpr vh⟩⟩, rfl⟩

private theorem rt_angles (g : Geom cs) :
    {z : ℝ | |z| < 1 ∧ ∃ r t, Wall cs r ∧ Wall cs t ∧ z = g.F (rt g r) (rt g t)}.Finite := by
  have h (T : Finset B) : (angleSet g T).Finite := by
    rw [angleSet]
    split
    next h => exact (h.prod h).image _
    next => exact Set.finite_empty
  apply (Set.finite_iUnion h).subset
  rintro z ⟨hz, r, t, hr, ht, rfl⟩
  obtain ⟨L, hl, lr, lt⟩ := meet_linear g hr ht (meet_of_pair g hr ht hz)
  exact pair_translate g r t hr ht L hl lr lt

private theorem wall_inv {r : W} (hr : Wall cs r) : r⁻¹ = r := by
  obtain ⟨x, s, rfl⟩ := hr
  rw [mul_inv_rev, mul_inv_rev, inv_inv, cs.inv_simple, mul_assoc]

private theorem self_side (g : Geom cs) {r : W} (hr : Wall cs r) : side cs r r := by
  apply (ev_sign g hr _).1.mpr
  rw [wall_inv hr]
  have e := ev_neg g hr 1
  rw [one_mul] at e
  rw [e]
  exact neg_lt_zero.mpr (by simpa [evH, act_one] using height_pos g hr)

private theorem small_pair (g : Geom cs) {r : W} (hr : ElemWall cs r) (a : B)
    (he : r ≠ cs.simple a) (hp : 0 < g.F (rt g r) (simpleVec a)) :
    g.F (rt g r) (simpleVec a) < 1 := by
  have hs := simple_wall cs a
  have meet : meetWall cs r (cs.simple a) := by
    intro i j
    by_cases h : i
    · by_cases k : j
      · refine ⟨r, iff_of_true (self_side g hr.1) h, iff_of_true ?_ k⟩
        by_contra hf
        have pp := sign_exact g r _ hs
        rw [if_neg hf, rt_simple, wall_inv hr.1, (rt_prop g hr.1).2.2,
          g.sym (simpleVec a)] at pp
        obtain ⟨b, hb, pb⟩ := rt_other g a hr.1 he
        have hw := wall_conj cs r hs
        rw [wall_inv hr.1] at hw
        have hn := (rt_prop g hw).1 b
        rw [← pp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sv_apply, if_neg hb] at hn
        nlinarith [mul_pos hp pb]
      · have hn : ¬ ∀ x, side cs r x → side cs (cs.simple a) x :=
          fun hd => he (hr.2 _ hs hd).symm
        push Not at hn
        obtain ⟨x, hx, hx'⟩ := hn
        exact ⟨x, iff_of_true hx h, iff_of_false hx' k⟩
    · by_cases k : j
      · have na : ¬ side cs r (cs.simple a) := by
          have e := side_shift cs a he 1
          rw [mul_one] at e
          rw [e]
          have h0 := ev_sign g (wall_conj cs (cs.simple a) hr.1) 1
          apply h0.2.mpr
          simpa [evH, act_one] using height_pos g (wall_conj cs (cs.simple a) hr.1)
        exact ⟨_, iff_of_false na h, iff_of_true (self_side g hs) k⟩
      · have no (t) (ht : Wall cs t) : ¬ side cs t 1 := by
          apply (ev_sign g ht _).2.mpr
          simpa [evH, act_one] using height_pos g ht
        exact ⟨1, iff_of_false (no _ hr.1) h, iff_of_false (no _ hs) k⟩
  have ht := pair_of_meet g hr.1 hs meet
  rw [rt_simple] at ht
  exact (le_abs_self _).trans_lt ht

private theorem elem_down (g : Geom cs) {r : W} (hr : ElemWall cs r) (a : B)
    (he : r ≠ cs.simple a) (hp : 0 < g.F (rt g r) (simpleVec a)) :
    ElemWall cs (cs.simple a * r * (cs.simple a)⁻¹) := by
  let c := fun t => cs.simple a * t * (cs.simple a)⁻¹
  have ci : Function.Injective c := fun _ _ e => mul_left_cancel (mul_right_cancel e)
  have hy : Wall cs (c r) := wall_conj cs _ hr.1
  have e : c r ≠ cs.simple a := fun h => he (ci (h.trans (show cs.simple a = c (cs.simple a) by
    dsimp only [c]; group)))
  have cc (z : W) : c (c z) = z := by
    dsimp only [c]
    rw [← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul, mul_assoc,
      ← mul_inv_rev, cs.simple_mul_simple_self, inv_one, mul_one]
  have neg : g.F (simpleVec a) (rt g (c r)) < 0 := by
    dsimp only [c]
    rw [g.sym, ← rt_shift g a hr.1 he, act_pull, cs.inv_simple, act_self, map_neg]
    exact neg_neg_of_pos hp
  have hn : ¬ side cs (cs.simple a) (c r) := by
    rw [rt_signs g _ _ (simple_wall cs a), rt_simple, wall_inv hy]
    intro h
    have h' := h a
    rw [(rt_prop g hy).2.2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sv_apply,
      if_pos rfl] at h'
    nlinarith [mul_nonpos_of_nonpos_of_nonneg neg.le ((rt_prop g hy).1 a)]
  exact elem_back cs (x := c r) hn hr he (self_side g hy)

private theorem cone_mono (g : Geom cs) (D : B → ℝ) (h : ∀ a, g.F D (simpleVec a) ≤ 0)
    (x : W) (i : B) : D i ≤ g.A x D i := by
  obtain ⟨u, hu⟩ := cs.wordProd_surjective x
  obtain ⟨v, hsub, hv, ev⟩ := red_sublist cs u
  rw [← hu, ← ev]
  clear hsub hu ev u x
  induction v with
  | nil => rw [CoxeterSystem.wordProd_nil, act_one]
  | cons a v ih =>
    have hv' := red_tail cs hv
    have p := g.ascent (cs.wordProd v)⁻¹ a (by
      rw [inv_inv, side_step cs hv']; exact red_excludes cs hv)
    have hq : g.F (g.A (cs.wordProd v) D) (simpleVec a) ≤ 0 := by
      rw [act_pull, g.sym, ← rf_sum]
      apply Finset.sum_nonpos
      intro j _
      rw [g.sym]
      exact mul_nonpos_of_nonneg_of_nonpos (p j) (h j)
    rw [CoxeterSystem.wordProd_cons, act_mul, g.reflect, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hi : 0 ≤ simpleVec a i := by rw [sv_apply]; split <;> norm_num
    have hn := mul_nonpos_of_nonpos_of_nonneg
      (show 2 * g.F (g.A (cs.wordProd v) D) (simpleVec a) ≤ 0 by linarith) hi
    linarith [ih hv']

private def pairOrder (a b : ℝ) := b ≤ a ∨ (-1 < a ∧ b < 1)

private def precedes (g : Geom cs) (r t : W) :=
  ∀ i, rt g r i ≤ rt g t i ∧ pairOrder (g.F (rt g r) (simpleVec i)) (g.F (rt g t) (simpleVec i))

private theorem prec_trans (g : Geom cs) {r s t : W} (h : precedes g r s) (k : precedes g s t) :
    precedes g r t := by
  intro i
  refine ⟨(h i).1.trans (k i).1, ?_⟩
  rcases (h i).2 with h1 | h1 <;> rcases (k i).2 with h2 | h2 <;>
    unfold pairOrder <;> grind

private theorem prec_step (g : Geom cs) {r : W} (hr : ElemWall cs r) (a : B)
    (he : r ≠ cs.simple a) (hp : 0 < g.F (rt g r) (simpleVec a)) :
    precedes g (cs.simple a * r * (cs.simple a)⁻¹) r := by
  intro i
  rw [← rt_shift g a hr.1 he, g.reflect]
  constructor
  · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact sub_le_self _ (mul_nonneg (by positivity) (by rw [sv_apply]; split <;> norm_num))
  · rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases e : a = i
    · subst i
      rw [g.diag]
      exact Or.inr ⟨by linarith [small_pair g hr a he hp], small_pair g hr a he hp⟩
    · left
      have hn := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2 * g.F (rt g r) (simpleVec a) by positivity) (g.off a i e)
      linarith

private noncomputable def shade (g : Geom cs) (r : W) (i : B) : ℝ :=
  let z := g.F (rt g r) (simpleVec i)
  max (-1) (min 1 z)

private theorem shade_finite (g : Geom cs) : (Set.range (shade g)).Finite := by
  let F := {z : ℝ | |z| < 1 ∧ ∃ r t, Wall cs r ∧ Wall cs t ∧ z = g.F (rt g r) (rt g t)}
  let T := insert 0 (insert 1 (insert (-1) F))
  have hF : F.Finite := rt_angles g
  have hT : T.Finite := ((hF.insert _).insert _).insert _
  have mem (r : W) (i : B) : shade g r i ∈ T := by
    by_cases h : Wall cs r
    · let z := g.F (rt g r) (simpleVec i)
      change max (-1) (min 1 z) ∈ T
      rcases le_or_gt 1 z with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Or.inr (.inl rfl)
      rw [min_eq_right h1.le]
      rcases le_or_gt z (-1) with h2 | h2
      · rw [max_eq_left h2]; exact Or.inr (.inr (.inl rfl))
      rw [max_eq_right h2.le]
      exact Or.inr (.inr (.inr ⟨abs_lt.mpr ⟨h2, h1⟩, r, cs.simple i, h, simple_wall cs i,
        by rw [rt_simple]⟩))
    · have hz : rt g r = 0 := by simp [rt,h]
      exact Or.inl (by simp [shade, hz])
  let D := {z : ℝ // z ∈ T}
  let _ : Finite D := hT
  apply (Set.finite_range (fun f : B → D => fun i => (f i).val)).subset
  rintro _ ⟨r, rfl⟩
  exact ⟨fun i => ⟨_, mem r i⟩, rfl⟩

private theorem prec_eq (g : Geom cs) {r t : W} (hr : Wall cs r) (ht : ElemWall cs t)
    (h : precedes g r t) (e : shade g r = shade g t) : r = t := by
  have hd (i : B) : g.F (rt g t - rt g r) (simpleVec i) ≤ 0 := by
    rw [map_sub, LinearMap.sub_apply, sub_nonpos]
    rcases (h i).2 with H | ⟨lo,hi⟩
    · exact H
    have q := congrFun e i
    simp only [shade] at q
    rw [min_eq_right hi.le] at q
    by_contra! hh
    rw [min_eq_right (hh.trans hi).le, max_eq_right lo.le,
      max_eq_right (lo.trans hh).le] at q
    linarith
  apply ht.2 _ hr
  intro x hx
  rw [rt_signs g _ _ ht.1] at hx
  rw [rt_signs g _ _ hr]
  intro i
  have mono := cone_mono g _ hd x⁻¹ i
  rw [map_sub, Pi.sub_apply, Pi.sub_apply] at mono
  linarith [(h i).1, hx i]

private def belowIn (g : Geom cs) (S : Finset (B → ℝ)) (t : W) :=
  ElemWall cs t ∧ ∀ r, Wall cs r → precedes g r t → shade g r ∈ S

private theorem below_finite (g : Geom cs) (S : Finset (B → ℝ)) : {t | belowIn g S t}.Finite := by
  classical
  suffices h : ∀ n (U : Finset (B → ℝ)), U.card = n → {t | belowIn g U t}.Finite from h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn
    let f : B × W → W := fun p => cs.simple p.1 * p.2 * (cs.simple p.1)⁻¹
    have fin (s) (hs : s ∈ U) :
        (f '' (Set.univ ×ˢ {t | belowIn g (U.erase s) t})).Finite :=
      (Set.finite_univ.prod (ih _ (hn ▸ Finset.card_erase_lt_of_mem hs) _ rfl)).image f
    apply ((Set.finite_range cs.simple).union (Set.Finite.biUnion U.finite_toSet fin)).subset
    rintro t ⟨ht, hall⟩
    by_cases h : t ∈ Set.range cs.simple
    · exact .inl h
    obtain ⟨a, _, hp, hh⟩ := rt_down g ht.1 (fun a e => h ⟨a, e.symm⟩)
    have ne : t ≠ cs.simple a := fun e => h ⟨a, e.symm⟩
    let r := cs.simple a * t * (cs.simple a)⁻¹
    have hs := hall t ht.1 (fun _ => ⟨le_rfl, Or.inl le_rfl⟩)
    have hrt := prec_step g ht a ne hp
    have hr : belowIn g (U.erase (shade g t)) r := by
      refine ⟨elem_down g ht a ne hp, ?_⟩
      intro u hu he
      have hut := prec_trans g he hrt
      refine Finset.mem_erase.mpr ⟨?_, hall u hu hut⟩
      intro eq
      have heq := prec_eq g hu ht hut eq
      subst u
      have ze : r = t := rt_inj g (wall_conj cs _ ht.1) ht.1
        (funext fun i => (hrt i).1.antisymm (he i).1)
      change htSq g r + 1 ≤ htSq g t at hh
      rw [ze] at hh
      linarith
    apply Or.inr
    apply Set.mem_biUnion hs
    refine ⟨(a,r), ⟨Set.mem_univ _, hr⟩, ?_⟩
    dsimp only [f,r]
    rw [← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul, mul_assoc,
      ← mul_inv_rev, cs.simple_mul_simple_self, inv_one, mul_one]

private theorem elem_finite (g : Geom cs) : {r | ElemWall cs r}.Finite := by
  classical
  apply (below_finite g (shade_finite g).toFinset).subset
  exact fun t ht => ⟨ht, fun r _ _ => (shade_finite g).mem_toFinset.mpr (Set.mem_range_self r)⟩

end RootProof
theorem root_facts (cs : CoxeterSystem M W) (I : Finset B)
    (h : ((Subgroup.closure (cs.simple '' {b | b ∉ I}) : Set W)).Finite) :
    Nonempty (RootData cs I) := by
  classical
  letI : Pres cs := use_pres cs
  obtain ⟨g⟩ := geom_exists cs
  let o : B ↪ ℕ := (Fintype.equivFin B).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  exact ⟨o, {u | BestWord cs o u}, best_regular cs o (elem_finite g),
    fun _ h => h, best_factor cs o, best_exists cs o, red_opt cs I, red_par g,
    red_coset cs (fun T u h => (red_par g T u h).mp), red_distinct cs, red_sep cs,
    g.F, g.sym, g.diag, g.off, g.A, g.reflect, g.iso, rt g, rt_simple g,
    fun _ hr => ⟨(rt_prop g hr).1, (rt_prop g hr).2.1⟩,
    fun x _ hr => rt_conj g x hr, rt_signs g, rt_support g, rt_connected g,
    rt_heights g, rt_angles g, fun _ _ hr ht =>
      ⟨pair_of_meet g hr ht, meet_of_pair g hr ht⟩⟩

structure Chart (cs : CoxeterSystem M W) (I T : Finset B) where
  dim : ℕ
  n : ℕ
  code : W → Fin n × (Fin dim → ℤ)
  injective : Set.InjOn code (Par cs T : Set W)
  next : Fin n → B → Fin n
  delta : Fin n → B → Fin dim → ℤ
  change : ∀ x ∈ Par cs T, ∀ b ∈ T, code (x * cs.simple b) =
    (next (code x).1 b, (code x).2 + delta (code x).1 b)
  inside : ∀ x ∈ Par cs T, ∃ u, InLetters T u ∧ cs.wordProd u = x ∧
    (u.filter (fun b => b ∈ I)).length = mI cs I x
  ends : ∀ g h : W, ∃ (exceptions : Finset W) (terms : Finset (W × W × ℕ)),
    (∀ z ∈ terms, z.1 ∈ Par cs T ∧ z.2.1 ∈ Par cs T) ∧
    ∀ t ∈ Par cs T, t ∉ exceptions →
      IsLeast ((fun z : W × W × ℕ => z.2.2 + mI cs I (z.1 * t * z.2.1)) ''
        (terms : Set (W × W × ℕ))) (mI cs I (g⁻¹ * t * h))

def Straddled (F : Set (Finset B)) (D : ℕ) (u v : List B) : Prop :=
  ∃ T ∈ F, ∃ x l r y, u = x ++ l ∧ v = r ++ y ∧ D < l.length ∧ D < r.length ∧
    InLetters T l ∧ InLetters T r

def Forced (cs : CoxeterSystem M W) (q : List B) : W → W → Prop :=
  Relation.TransGen (fun b c => ¬ Commute b c ∧
    ∃ x y z, steps cs q = x ++ (b :: y) ++ (c :: z))

structure Barriers (cs : CoxeterSystem M W) (I : Finset B) (R : RootData cs I) where
  family : Set (Finset B)
  D : ℕ
  overlap : ∀ T ∈ family, ∀ U ∈ family, T ≠ U →
    ∀ l, Reduced cs l → InLetters T l → InLetters U l → l.length ≤ D
  charts : ∀ T ∈ family, Nonempty (Chart cs I T)
  N : ℕ
  center : List B → Set W → Set W
  subset : ∀ q X, center q X ⊆ X
  mono : ∀ q : List B, Monotone (center q)
  loss : ∀ q, Reduced cs q → ∀ X ⊆ crossed cs q, (X \ center q X).ncard ≤ N
  avoid : ∀ q u v, Reduced cs q → u ++ v ∈ R.words →
    cs.wordProd q = cs.wordProd (u ++ v) → ¬ Straddled family D u v →
    ∀ b ∈ center q (crossed cs q \ crossed cs u), ∀ c ∈ center q (crossed cs u),
      ¬ Forced cs q b c



section BarrierProof

variable {cs : CoxeterSystem M W} {I T U : Finset B} {q u v : List B} {x y z r : W}

omit [Fintype B] [DecidableEq B] in
private theorem brLeft (h : Reduced cs (u ++ v)) : Reduced cs u := by
  intro w hw
  have a := h (w ++ v) (by simp only [CoxeterSystem.wordProd_append, hw])
  simpa only [List.length_append, Nat.add_le_add_iff_right] using a

omit [Fintype B] [DecidableEq B] in
private theorem brRight (h : Reduced cs (u ++ v)) : Reduced cs v := by
  intro w hw
  have a := h (u ++ w) (by simp only [CoxeterSystem.wordProd_append, hw])
  simpa only [List.length_append, Nat.add_le_add_iff_left] using a

omit [Fintype B] [DecidableEq B] in
private theorem brSteps (cs : CoxeterSystem M W) (u : List B) :
    (steps cs u).length = u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [steps, ih]

omit [Fintype B] [DecidableEq B] in
private theorem brAppend (cs : CoxeterSystem M W) (u v : List B) :
    steps cs (u ++ v) = steps cs u ++
      (steps cs v).map (fun r => cs.wordProd u * r * (cs.wordProd u)⁻¹) := by
  induction u with
  | nil => simp [steps, CoxeterSystem.wordProd_nil]
  | cons b u ih =>
    simp only [List.cons_append, steps, ih, List.map_append, List.map_map,
      CoxeterSystem.wordProd_cons, mul_inv_rev, Function.comp_def, mul_assoc]

omit [Fintype B] [DecidableEq B] in
private theorem brWall (hr : r ∈ crossed cs u) : Wall cs r := by
  change r ∈ steps cs u at hr
  induction u generalizing r with
  | nil => simp [steps] at hr
  | cons b u ih =>
    simp only [steps, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨t, ht, rfl⟩
    · exact ⟨1, b, by simp⟩
    obtain ⟨a, s, rfl⟩ := ih ht
    exact ⟨cs.simple b * a, s, by simp only [mul_inv_rev, mul_assoc]⟩

omit [Fintype B] [DecidableEq B] in
private theorem brOne (cs : CoxeterSystem M W) (r : W) : ¬ side cs r 1 := by
  rintro ⟨w, hw, he, hr⟩
  have l := hw [] (cs.wordProd_nil.trans he.symm)
  have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l)
  simp [this, crossed, steps] at hr

private theorem brSide (R : RootData cs I) (h : Reduced cs u) :
    r ∈ crossed cs u ↔ side cs r (cs.wordProd u) := by
  simpa [brOne] using R.separation u h 1 r

omit [Fintype B] [DecidableEq B] in
private theorem brSimple (cs : CoxeterSystem M W) {b : B} (h : b ∈ T) :
    cs.simple b ∈ Par cs T := Subgroup.subset_closure ⟨b, h, rfl⟩

omit [Fintype B] [DecidableEq B] in
private theorem brParMono (cs : CoxeterSystem M W) (h : T ⊆ U) :
    Par cs T ≤ Par cs U := by
  apply Subgroup.closure_mono
  exact Set.image_mono (show (T : Set B) ⊆ U from fun _ hi => h hi)

omit [Fintype B] [DecidableEq B] in
private theorem brStepsPar (hu : InLetters T u) (hr : r ∈ crossed cs u) :
    r ∈ Par cs T := by
  change r ∈ steps cs u at hr
  induction u generalizing r with
  | nil => simp [steps] at hr
  | cons b u ih =>
    have hb := brSimple cs (hu b List.mem_cons_self)
    simp only [steps, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨t, ht, rfl⟩
    · exact hb
    exact (Par cs T).mul_mem ((Par cs T).mul_mem hb
      (ih (fun a ha => hu a (List.mem_cons_of_mem _ ha)) ht)) ((Par cs T).inv_mem hb)

private theorem brParSide (R : RootData cs I) (hx : x ∈ Par cs T)
    (hr : side cs r x) : r ∈ Par cs T := by
  obtain ⟨u, hu, rfl, hr⟩ := hr
  exact brStepsPar ((R.restricted T u hu).mp hx) hr

omit [Fintype B] [DecidableEq B] in
private theorem brParProd (h : ∀ r ∈ crossed cs u, r ∈ Par cs T) :
    cs.wordProd u ∈ Par cs T := by
  induction u with
  | nil => rw [CoxeterSystem.wordProd_nil]; exact (Par cs T).one_mem
  | cons b u ih =>
    have hb := h (cs.simple b) (by simp [crossed, steps])
    rw [CoxeterSystem.wordProd_cons]
    refine (Par cs T).mul_mem hb (ih ?_)
    intro r hr
    have ha := h (cs.simple b * r * (cs.simple b)⁻¹)
      (by exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    simpa only [inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one] using
      (Par cs T).mul_mem ((Par cs T).inv_mem hb) ((Par cs T).mul_mem ha hb)

private theorem brOutside (R : RootData cs I) (hx : x ∉ Par cs T) :
    ∃ r, Wall cs r ∧ r ∉ Par cs T ∧ side cs r x := by
  obtain ⟨u, hu, rfl, _⟩ := R.optimal x
  by_contra! h
  exact hx (brParProd fun r hr => by
    by_contra hn
    exact h r (brWall hr) hn ((brSide R hu).mp hr))

private def brSep (cs : CoxeterSystem M W) (x y : W) : Set W :=
  {r | ¬ (side cs r x ↔ side cs r y)}

private theorem brSepEq (R : RootData cs I) (hu : Reduced cs u) (x : W) :
    brSep cs x (x * cs.wordProd u) =
      (fun r => x * r * x⁻¹) '' crossed cs u := by
  ext r
  constructor
  · intro h
    have he : x * (x⁻¹ * r * x) * x⁻¹ = r := by group
    exact ⟨_, (R.separation u hu x _).mpr (by rw [he]; exact h), he⟩
  · rintro ⟨r, hr, rfl⟩
    exact (R.separation u hu x _).mp hr

private theorem brSepSize (R : RootData cs I) (hu : Reduced cs u) (x : W) :
    (brSep cs x (x * cs.wordProd u)).ncard = u.length := by
  classical
  rw [brSepEq R hu, Set.ncard_image_of_injOn (by
    intro a _ b _ hab
    exact mul_left_cancel (mul_right_cancel hab : x * a = x * b))]
  have he : crossed cs u = (↑(steps cs u).toFinset : Set W) := by ext; simp [crossed]
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup (R.distinct u hu), brSteps]

private theorem brSepFinite (R : RootData cs I) (x y : W) :
    (brSep cs x y).Finite := by
  obtain ⟨u, hu, he, _⟩ := R.optimal (x⁻¹ * y)
  have eq : y = x * cs.wordProd u := by rw [he, mul_inv_cancel_left]
  rw [eq, brSepEq R hu]
  classical
  have hf : (crossed cs u).Finite := by
    exact ((steps cs u).toFinset.finite_toSet).subset fun _ h => List.mem_toFinset.mpr h
  exact hf.image _

omit [Fintype B] [DecidableEq B] in
private theorem brSepSymm (cs : CoxeterSystem M W) (x y : W) :
    brSep cs x y = brSep cs y x := by
  ext r
  exact not_congr Iff.comm

private theorem brBetween (R : RootData cs I) (huv : Reduced cs (u ++ v)) (x r : W) :
    (side cs r x ↔ side cs r (x * cs.wordProd (u ++ v))) →
      (side cs r x ↔ side cs r (x * cs.wordProd u)) := by
  intro he
  by_contra hn
  have h : r ∈ brSep cs x (x * cs.wordProd u) := hn
  rw [brSepEq R (brLeft huv)] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact (R.separation _ huv x s).mp
    (by unfold crossed; simp only [Set.mem_setOf_eq, brAppend, List.mem_append]; exact Or.inl hs) he


private def brWide (cs : CoxeterSystem M W) (T U : Finset B) (C : ℕ) : Prop :=
  ∀ r, Wall cs r → r ∉ Par cs U →
    ∃ F : Set W, F.Finite ∧ F.ncard ≤ C ∧
      ∀ t, Wall cs t → t ∈ Par cs T → meetWall cs r t → t ∈ F

omit [Fintype B] [DecidableEq B] in
private theorem brOpposite (h₁ : side cs r x) (h₂ : side cs r y)
    (h₃ : ¬ side cs r 1) (h₄ : ¬ side cs r z)
    {t : W} (h₅ : t ∈ brSep cs x y) (h₆ : side cs t z) :
    meetWall cs r t := by
  have h₇ := brOne cs t
  change ¬ (side cs t x ↔ side cs t y) at h₅
  intro i j
  by_cases hi : i
  · by_cases hj : side cs t x ↔ j
    · exact ⟨x, iff_of_true h₁ hi, hj⟩
    · exact ⟨y, iff_of_true h₂ hi, by tauto⟩
  · by_cases hj : j
    · exact ⟨z, iff_of_false h₄ hi, iff_of_true h₆ hj⟩
    · exact ⟨1, iff_of_false h₃ hi, iff_of_false h₇ hj⟩

private theorem brHalf (R : RootData cs I) {C : ℕ} (hw : brWide cs T U C)
    (hr : Wall cs r) (ho : r ∉ Par cs U) (hx : side cs r x) (hy : side cs r y)
    {E : Set W} (he : E.Finite)
    (hs : ∀ t ∈ brSep cs x y, t ∈ E ∨ (Wall cs t ∧ t ∈ Par cs T ∧ side cs t z))
    (hz : z ∈ Par cs U) :
    (brSep cs x y).ncard ≤ E.ncard + C := by
  obtain ⟨F, hf, hn, hm⟩ := hw r hr ho
  have sub : brSep cs x y ⊆ E ∪ F := by
    intro t ht
    rcases hs t ht with he' | ⟨htw, htT, htz⟩
    · exact Or.inl he'
    exact Or.inr (hm t htw htT (brOpposite hx hy (brOne cs r)
      (fun a => ho (brParSide R hz a)) ht htz))
  exact (Set.ncard_le_ncard sub (he.union hf)).trans
    ((Set.ncard_union_le E F).trans (Nat.add_le_add (le_refl _) hn))

private theorem brMiddle (R : RootData cs I) {C : ℕ} (hw : brWide cs T U C)
    (htu : T ⊆ U) (hz : z ∈ Par cs T) {a : W}
    (hb : ∀ t, (side cs t x ↔ side cs t a) → (side cs t x ↔ side cs t y))
    (hl : (brSep cs 1 x).ncard + (brSep cs z a).ncard + C < (brSep cs x y).ncard)
    (hr : (brSep cs 1 x).ncard + (brSep cs z a).ncard + C < (brSep cs a y).ncard) :
    y ∈ Par cs U := by
  by_contra hn
  obtain ⟨r, hrw, ho, hy⟩ := brOutside R hn
  let E := brSep cs 1 x ∪ brSep cs z a
  have he : E.Finite := (brSepFinite R _ _).union (brSepFinite R _ _)
  have hsize : E.ncard ≤ (brSep cs 1 x).ncard + (brSep cs z a).ncard :=
    Set.ncard_union_le _ _
  have sub (t : W) (ht : t ∈ brSep cs x a) :
      t ∈ E ∨ (Wall cs t ∧ t ∈ Par cs T ∧ side cs t z) := by
    by_cases hn : t ∈ E
    · exact Or.inl hn
    have h₁ : side cs t 1 ↔ side cs t x := by
      by_contra h
      exact hn (Or.inl h)
    have h₂ : side cs t z ↔ side cs t a := by
      by_contra h
      exact hn (Or.inr h)
    have htz : side cs t z := by
      change ¬ (side cs t x ↔ side cs t a) at ht
      have := brOne cs t
      tauto
    have htw : Wall cs t := by
      obtain ⟨_, _, _, hm⟩ := htz
      exact brWall hm
    exact Or.inr ⟨htw, brParSide R hz htz, htz⟩
  by_cases hx : side cs r x
  · have h := brHalf R hw hrw ho hx hy he
      (fun t ht => sub t fun h => ht (hb t h)) (brParMono cs htu hz)
    omega
  · have ha : side cs r a := by
      by_contra h
      exact hx ((hb r (iff_of_false hx h)).mpr hy)
    have h := brHalf R hw hrw ho ha hy he
      (fun t ht => sub t fun h => ht (h.symm.trans (hb t h))) (brParMono cs htu hz)
    omega

private theorem brCut (R : RootData cs I) {C : ℕ} (hw : brWide cs T U C)
    (htu : T ⊆ U) (hz : z ∈ Par cs T) (hu : Reduced cs (u ++ v))
    (he : x * cs.wordProd (u ++ v) = y)
    (hl : (brSep cs 1 x).ncard + (brSep cs z y).ncard + C < u.length)
    (hr : (brSep cs 1 x).ncard + (brSep cs z y).ncard + C < v.length) :
    x * cs.wordProd u ∈ Par cs U := by
  apply brMiddle R hw htu hz (x := x) (a := y)
  · rw [← he]
    exact brBetween R hu x
  · rw [brSepSize R (brLeft hu)]
    exact hl
  · have hey : y = (x * cs.wordProd u) * cs.wordProd v := by
      rw [← he, CoxeterSystem.wordProd_append, mul_assoc]
    rw [brSepSymm cs y, hey, brSepSize R (brRight hu), ← hey]
    exact hr


variable {V : Finset B}

omit [Fintype B] in
private theorem brSubadd (cs : CoxeterSystem M W) (I : Finset B) (a b : W) :
    mI cs I (a * b) ≤ mI cs I a + mI cs I b := by
  obtain ⟨u, hu, cu⟩ := min_word cs I a
  obtain ⟨v, hv, cv⟩ := min_word cs I b
  simpa only [CoxeterSystem.wordProd_append, hu, hv, List.filter_append, List.length_append,
    cu, cv] using cost_on_word cs I (u ++ v)

omit [Fintype B] in
private theorem brCostOne (cs : CoxeterSystem M W) (I : Finset B) : mI cs I 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [CoxeterSystem.wordProd_nil, List.filter_nil, List.length_nil] using
    cost_on_word cs I []

private def brComm (cs : CoxeterSystem M W) (T V : Finset B) : Prop :=
  ∀ a ∈ Par cs T, ∀ b ∈ Par cs V, Commute a b

private theorem brSplitWord (R : RootData cs I) (hc : brComm cs T V)
    (hu : InLetters (T ∪ V) u) :
    ∃ a ∈ Par cs T, ∃ b ∈ Par cs V, cs.wordProd u = a * b ∧
      mI cs I a + mI cs I b ≤ (u.filter (fun b => b ∈ I)).length := by
  induction u with
  | nil =>
    exact ⟨1, (Par cs T).one_mem, 1, (Par cs V).one_mem, by simp [CoxeterSystem.wordProd_nil],
      by simp [brCostOne]⟩
  | cons s u ih =>
    obtain ⟨a, ha, b, hb, he, hl⟩ := ih (fun i hi => hu i (List.mem_cons_of_mem _ hi))
    have h := cost_on_word cs I [s]
    rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one] at h
    have eq : ((s :: u).filter (fun b => b ∈ I)).length =
        (([s] : List B).filter (fun b => b ∈ I)).length +
        (u.filter (fun b => b ∈ I)).length := by
      rw [← List.length_append, ← List.filter_append]
      rfl
    rw [CoxeterSystem.wordProd_cons, he, eq]
    rcases Finset.mem_union.mp (hu s List.mem_cons_self) with hs | hs
    · refine ⟨cs.simple s * a, (Par cs T).mul_mem (brSimple cs hs) ha, b, hb,
        (mul_assoc _ _ _).symm, ?_⟩
      have := brSubadd cs I (cs.simple s) a
      omega
    · refine ⟨a, ha, cs.simple s * b, (Par cs V).mul_mem (brSimple cs hs) hb, ?_, ?_⟩
      · rw [← mul_assoc, ← (hc a ha _ (brSimple cs hs)).eq, mul_assoc]
      · have := brSubadd cs I (cs.simple s) b
        omega

private theorem brSplit (R : RootData cs I) (hc : brComm cs T V)
    (hx : x ∈ Par cs (T ∪ V)) :
    ∃ a ∈ Par cs T, ∃ b ∈ Par cs V, x = a * b ∧
      mI cs I a + mI cs I b = mI cs I x := by
  obtain ⟨u, hu, rfl, hcost⟩ := R.optimal x
  obtain ⟨a, ha, b, hb, he, hl⟩ :=
    brSplitWord R hc ((R.restricted _ u hu).mp hx)
  rw [hcost] at hl
  exact ⟨a, ha, b, hb, he, le_antisymm hl (he.symm ▸ brSubadd cs I a b)⟩

private theorem brTrivial (R : RootData cs I) (hd : Disjoint T V)
    (ht : x ∈ Par cs T) (hv : x ∈ Par cs V) : x = 1 := by
  obtain ⟨u, hu, rfl, _⟩ := R.optimal x
  cases u with
  | nil => exact cs.wordProd_nil
  | cons b u =>
    exact False.elim (Finset.disjoint_left.mp hd
      (((R.restricted _ _ hu).mp ht) b List.mem_cons_self)
      (((R.restricted _ _ hu).mp hv) b List.mem_cons_self))

private theorem brAdd (R : RootData cs I) (hd : Disjoint T V)
    (hc : brComm cs T V) (hx : x ∈ Par cs T) (hy : y ∈ Par cs V) :
    mI cs I (x * y) = mI cs I x + mI cs I y := by
  have hxy : x * y ∈ Par cs (T ∪ V) := (Par cs _).mul_mem
    (brParMono cs Finset.subset_union_left hx) (brParMono cs Finset.subset_union_right hy)
  obtain ⟨a, ha, b, hb, he, hl⟩ := brSplit R hc hxy
  have eq : x⁻¹ * a = y * b⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← he, inv_mul_cancel_left]
  have ea := brTrivial R hd ((Par cs T).mul_mem ((Par cs T).inv_mem hx) ha)
    (eq.symm ▸ (Par cs V).mul_mem hy ((Par cs V).inv_mem hb))
  have e : x = a := inv_mul_eq_one.mp ea
  subst a
  have f : y = b := mul_left_cancel he
  subst b
  exact hl.symm

private theorem brFactors (R : RootData cs I) (hd : Disjoint T V) (hc : brComm cs T V)
    (hx : x ∈ Par cs (T ∪ V)) (hy : y ∈ Par cs (T ∪ V)) :
    ∃ a ∈ Par cs T, ∃ b ∈ Par cs T, ∃ c : ℕ, ∀ t ∈ Par cs T,
      mI cs I (x⁻¹ * t * y) = c + mI cs I (a * t * b) := by
  obtain ⟨a, ha, p, hp, rfl, _⟩ := brSplit R hc hx
  obtain ⟨b, hb, d, hd', rfl, _⟩ := brSplit R hc hy
  refine ⟨a⁻¹, (Par cs T).inv_mem ha, b, hb, mI cs I (p⁻¹ * d), ?_⟩
  intro t ht
  have h₁ := (Par cs T).mul_mem ((Par cs T).mul_mem ((Par cs T).inv_mem ha) ht) hb
  have h₂ := (Par cs V).inv_mem hp
  have he : (a * p)⁻¹ * t * (b * d) = a⁻¹ * t * b * (p⁻¹ * d) := by
    rw [← mul_assoc (a⁻¹ * t * b), (hc _ h₁ _ h₂).eq]
    group
  rw [he, brAdd R hd hc h₁ ((Par cs V).mul_mem h₂ hd'), Nat.add_comm]


omit [DecidableEq B] in
private theorem brBall (cs : CoxeterSystem M W) (n : ℕ) :
    ∃ F : Set W, F.Finite ∧ ∀ u : List B, u.length ≤ n → cs.wordProd u ∈ F := by
  induction n with
  | zero =>
    refine ⟨{1}, Set.finite_singleton _, fun u hu => ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu), CoxeterSystem.wordProd_nil]
    exact Set.mem_singleton _
  | succ n ih =>
    obtain ⟨F, hf, h⟩ := ih
    let f : B × W → W := fun p => cs.simple p.1 * p.2
    refine ⟨insert 1 (f '' ((Set.univ : Set B) ×ˢ F)),
      ((Set.finite_univ.prod hf).image f).insert _, ?_⟩
    rintro (_ | ⟨s,u⟩) hu
    · rw [CoxeterSystem.wordProd_nil]
      exact Set.mem_insert _ _
    · rw [CoxeterSystem.wordProd_cons]
      exact Or.inr ⟨(s, cs.wordProd u), ⟨Set.mem_univ _, h u (by simpa using hu)⟩, rfl⟩

omit [Fintype B] [DecidableEq B] in
private theorem brDivide (q : List B) (k : ℕ) (hk : k + k ≤ q.length) :
    ∃ a b c, q = a ++ b ++ c ∧ a.length = k ∧ c.length = k := by
  refine ⟨q.take k, (q.drop k).take ((q.drop k).length - k),
    (q.drop k).drop ((q.drop k).length - k), ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rw [List.length_take]; omega
  · simp only [List.length_drop]; omega

omit [Fintype B] in
private theorem brTripleLe (cs : CoxeterSystem M W) (I : Finset B) (g h x y t : W) :
    mI cs I (g⁻¹ * t * h) ≤ mI cs I (g⁻¹ * x) + mI cs I (y⁻¹ * h) +
      mI cs I (x⁻¹ * t * y) := by
  have a := brSubadd cs I (g⁻¹ * x * (x⁻¹ * t * y)) (y⁻¹ * h)
  have b := brSubadd cs I (g⁻¹ * x) (x⁻¹ * t * y)
  rw [show g⁻¹ * x * (x⁻¹ * t * y) * (y⁻¹ * h) = g⁻¹ * t * h by group] at a
  omega

private theorem brTriple (R : RootData cs I) {C : ℕ} (hw : brWide cs T U C)
    (htu : T ⊆ U) (g h : W) {t : W} (ht : t ∈ Par cs T)
    (a b c : List B) (hred : Reduced cs (a ++ b ++ c))
    (he : cs.wordProd (a ++ b ++ c) = g⁻¹ * t * h)
    (hcost : ((a ++ b ++ c).filter (fun i => i ∈ I)).length = mI cs I (g⁻¹ * t * h))
    (ha : (brSep cs 1 g).ncard + (brSep cs 1 h).ncard + C < a.length)
    (hd : (brSep cs 1 g).ncard + (brSep cs 1 h).ncard + C < c.length) :
    g * cs.wordProd a ∈ Par cs U ∧ h * (cs.wordProd c)⁻¹ ∈ Par cs U ∧
    mI cs I (g⁻¹ * (g * cs.wordProd a)) + mI cs I ((h * (cs.wordProd c)⁻¹)⁻¹ * h) +
      mI cs I ((g * cs.wordProd a)⁻¹ * t * (h * (cs.wordProd c)⁻¹)) ≤ mI cs I (g⁻¹ * t * h) := by
  have hg : g * cs.wordProd (a ++ b ++ c) = t * h := by rw [he]; group
  have size : (brSep cs t (t * h)).ncard = (brSep cs 1 h).ncard := by
    obtain ⟨w, hw', ew, _⟩ := R.optimal h
    rw [← ew, brSepSize R hw' t, ← brSepSize R hw' 1, one_mul]
  have hx := brCut R hw htu ht (u := a) (v := b ++ c)
    (by rw [← List.append_assoc]; exact hred) (x := g) (y := t * h)
    (by rw [← List.append_assoc]; exact hg) (by rw [size]; exact ha)
    (by rw [size, List.length_append]; omega)
  have hy := brCut R hw htu ht hred hg
    (by rw [size, List.length_append]; omega) (by rw [size]; exact hd)
  rw [CoxeterSystem.wordProd_append] at hg
  have eq : h * (cs.wordProd c)⁻¹ = t⁻¹ * (g * cs.wordProd (a ++ b)) := by
    rw [← mul_assoc] at hg
    rw [eq_mul_inv_iff_mul_eq.mpr hg]
    group
  refine ⟨hx, eq.symm ▸ (Par cs U).mul_mem ((Par cs U).inv_mem (brParMono cs htu ht)) hy, ?_⟩
  have em : (g * cs.wordProd a)⁻¹ * t * (h * (cs.wordProd c)⁻¹) = cs.wordProd b := by
    rw [eq, CoxeterSystem.wordProd_append]
    group
  rw [em, inv_mul_cancel_left, show (h * (cs.wordProd c)⁻¹)⁻¹ * h = cs.wordProd c by group]
  simp only [List.filter_append, List.length_append] at hcost
  have h₁ := cost_on_word cs I a
  have h₂ := cost_on_word cs I b
  have h₃ := cost_on_word cs I c
  omega

private def brEnds (cs : CoxeterSystem M W) (I T : Finset B) : Prop :=
  ∀ g h : W, ∃ (exceptions : Finset W) (terms : Finset (W × W × ℕ)),
    (∀ z ∈ terms, z.1 ∈ Par cs T ∧ z.2.1 ∈ Par cs T) ∧
    ∀ t ∈ Par cs T, t ∉ exceptions →
      IsLeast ((fun z : W × W × ℕ => z.2.2 + mI cs I (z.1 * t * z.2.1)) ''
        (terms : Set (W × W × ℕ))) (mI cs I (g⁻¹ * t * h))

private theorem brProveEnds (R : RootData cs I) (hd : Disjoint T V) (hc : brComm cs T V)
    {C : ℕ} (hw : brWide cs T (T ∪ V) C) : brEnds cs I T := by
  classical
  intro g h
  let k := (brSep cs 1 g).ncard + (brSep cs 1 h).ncard + C + 1
  obtain ⟨E, hE, he⟩ := brBall cs (k + k)
  obtain ⟨F, hF, hf⟩ := brBall cs k
  let exc : Set W := (fun d => g * d * h⁻¹) '' E
  have hexc : exc.Finite := hE.image _
  let P : Set (W × W) := {p | p ∈ F ×ˢ F ∧
    g * p.1 ∈ Par cs (T ∪ V) ∧ h * p.2⁻¹ ∈ Par cs (T ∪ V)}
  have hp : P.Finite := (hF.prod hF).subset fun _ h' => h'.1
  have select (p : P) : ∃ z : W × W × ℕ, z.1 ∈ Par cs T ∧ z.2.1 ∈ Par cs T ∧
      ∀ t ∈ Par cs T, z.2.2 + mI cs I (z.1 * t * z.2.1) =
        mI cs I (g⁻¹ * (g * p.val.1)) + mI cs I ((h * p.val.2⁻¹)⁻¹ * h) +
          mI cs I ((g * p.val.1)⁻¹ * t * (h * p.val.2⁻¹)) := by
    obtain ⟨a, ha, b, hb, d, hd'⟩ := brFactors R hd hc p.property.2.1 p.property.2.2
    refine ⟨(a, b, mI cs I (g⁻¹ * (g * p.val.1)) +
      mI cs I ((h * p.val.2⁻¹)⁻¹ * h) + d), ha, hb, ?_⟩
    intro t ht
    rw [hd' t ht]
    exact Nat.add_assoc _ _ _
  choose f h₁ h₂ h₃ using select
  letI : Fintype P := hp.fintype
  have hterm := Set.finite_range f
  refine ⟨hexc.toFinset, hterm.toFinset, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, rfl⟩ := hterm.mem_toFinset.mp hz
    exact ⟨h₁ p, h₂ p⟩
  intro t ht hne
  have bound (p : P) : mI cs I (g⁻¹ * t * h) ≤
      (f p).2.2 + mI cs I ((f p).1 * t * (f p).2.1) := by
    rw [h₃ p t ht]
    exact brTripleLe cs I _ _ _ _ _
  constructor
  · obtain ⟨q, hq, eq, cq⟩ := R.optimal (g⁻¹ * t * h)
    have long : k + k ≤ q.length := by
      by_contra! hl
      exact hne (hexc.mem_toFinset.mpr ⟨_, he q hl.le, by dsimp; rw [eq]; group⟩)
    obtain ⟨a,b,c,rfl,ha,hc'⟩ := brDivide q k long
    obtain ⟨hx, hy, hl⟩ := brTriple R hw Finset.subset_union_left g h ht a b c hq eq cq
      (by rw [ha]; exact Nat.lt_succ_self _) (by rw [hc']; exact Nat.lt_succ_self _)
    let p : P := ⟨(cs.wordProd a, cs.wordProd c), ⟨hf a ha.le, hf c hc'.le⟩, hx, hy⟩
    refine ⟨f p, hterm.mem_toFinset.mpr ⟨p, rfl⟩, le_antisymm ?_ (bound p)⟩
    exact (h₃ p t ht).le.trans hl
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, rfl⟩ := hterm.mem_toFinset.mp hz
    exact bound p


private def brSmall (R : RootData cs I) (T : Finset B) : Prop :=
  ∀ r, Wall cs r → r ∈ Par cs T → ∀ j ∈ T, |R.form (R.root r) (simpleVec j)| ≤ 1

omit [Fintype B] [DecidableEq B] in
private theorem brSimpleWall (cs : CoxeterSystem M W) (i : B) :
    Wall cs (cs.simple i) := ⟨1, i, by simp⟩

private theorem brAct (R : RootData cs I) (a b : W) (w : B → ℝ) :
    R.act (a * b) w = R.act a (R.act b w) := by
  rw [map_mul]
  rfl

private theorem brFaith (R : RootData cs I) (hx : x ∈ Par cs T)
    (he : ∀ i ∈ T, R.act x⁻¹ (simpleVec i) = simpleVec i) : x = 1 := by
  obtain ⟨u, hu, rfl, _⟩ := R.optimal x
  cases u with
  | nil => exact cs.wordProd_nil
  | cons i u =>
    have hi := (R.restricted T _ hu).mp hx i List.mem_cons_self
    have hs : side cs (cs.simple i) (cs.wordProd (i :: u)) :=
      ⟨i :: u, hu, rfl, by simp [crossed, steps]⟩
    have hle := (R.signs _ _ (brSimpleWall cs i)).mp hs i
    rw [R.simple, he i hi] at hle
    norm_num [simpleVec] at hle

private theorem brDetect (R : RootData cs I) (hx : x ∈ Par cs T) (hy : y ∈ Par cs T)
    (he : ∀ i ∈ T, R.act x⁻¹ (simpleVec i) = R.act y⁻¹ (simpleVec i)) : x = y := by
  apply mul_inv_eq_one.mp
  apply brFaith R ((Par cs T).mul_mem hx ((Par cs T).inv_mem hy))
  intro i hi
  rw [mul_inv_rev, inv_inv, brAct, he i hi, ← brAct, mul_inv_cancel, map_one]
  rfl

private theorem brOrthComm (R : RootData cs I) (i j : B)
    (ho : R.form (simpleVec i) (simpleVec j) = 0) :
    Commute (cs.simple i) (cs.simple j) := by
  have h₁ := brSimple cs (Finset.mem_univ i)
  have h₂ := brSimple cs (Finset.mem_univ j)
  have ho' := (R.symm _ _).trans ho
  apply brDetect R ((Par cs _).mul_mem h₁ h₂) ((Par cs _).mul_mem h₂ h₁)
  intro s _
  simp only [mul_inv_rev, CoxeterSystem.inv_simple, brAct, R.action, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, ho, ho', smul_zero, sub_zero]
  abel

omit [Fintype B] in
private theorem brCommAll (h : ∀ i ∈ T, ∀ j ∈ V, Commute (cs.simple i) (cs.simple j)) :
    brComm cs T V := by
  intro a ha b hb
  have aux (i : B) (hi : i ∈ T) : Commute (cs.simple i) b := by
    induction hb using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact h i hi j hj
    | one => exact Commute.one_right _
    | mul x y _ _ hx hy => exact hx.mul_right hy
    | inv x _ hx => exact hx.inv_right
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact aux i hi
  | one => exact Commute.one_left _
  | mul x y _ _ hx hy => exact hx.mul_left hy
  | inv x _ hx => exact hx.inv_left

private def brAngles (R : RootData cs I) : Set ℝ :=
  {z : ℝ | |z| < 1 ∧ ∃ r t, Wall cs r ∧ Wall cs t ∧ z = R.form (R.root r) (R.root t)}

private def brVals (R : RootData cs I) : Set ℝ :=
  insert 0 (insert 1 (insert (-1) (brAngles R)))

private theorem brValsFin (R : RootData cs I) : (brVals R).Finite :=
  ((R.angles.insert _).insert _).insert _

private theorem brPair (R : RootData cs I) (hs : brSmall R T)
    (hr : Wall cs r) (ht : r ∈ Par cs T) (j : B) (hj : j ∈ T) :
    R.form (R.root r) (simpleVec j) ∈ brVals R := by
  rcases (hs r hr ht j hj).eq_or_lt with h | h
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
  exact Or.inr (Or.inr (Or.inr ⟨h, r, cs.simple j, hr, brSimpleWall cs j, by rw [R.simple]⟩))

private noncomputable def brRep (R : RootData cs I) (T : Finset B) (x : W) (i : B) : B → ℝ :=
  if i ∈ T then R.act x⁻¹ (simpleVec i) else 0

private noncomputable def brSig (R : RootData cs I) (T : Finset B) (x : W) (i j : B) : ℝ :=
  if j ∈ T then R.form (brRep R T x i) (simpleVec j) else 0

private theorem brSigFinite (R : RootData cs I) (hs : brSmall R T) :
    (brSig R T '' (Par cs T : Set W)).Finite := by
  let F := brVals R ∪ (fun z : ℝ => -z) '' brVals R
  have hf : F.Finite := (brValsFin R).union ((brValsFin R).image _)
  letI : Fintype F := hf.fintype
  have zero : (0 : ℝ) ∈ F := Or.inl (Or.inl rfl)
  have h (x : W) (hx : x ∈ Par cs T) (i j : B) : brSig R T x i j ∈ F := by
    by_cases hj : j ∈ T
    · by_cases hi : i ∈ T
      · rw [brSig, if_pos hj, brRep, if_pos hi, ← R.simple i]
        have hw : Wall cs (x⁻¹ * cs.simple i * (x⁻¹)⁻¹) := ⟨x⁻¹, i, rfl⟩
        have ht := (Par cs T).mul_mem ((Par cs T).mul_mem ((Par cs T).inv_mem hx)
          (brSimple cs hi)) ((Par cs T).inv_mem ((Par cs T).inv_mem hx))
        have hp := brPair R hs hw ht j hj
        rcases R.conjugate x⁻¹ _ (brSimpleWall cs i) with e | e
        · rw [e]; exact Or.inl hp
        · rw [e, map_neg, LinearMap.neg_apply]; exact Or.inr ⟨_, hp, rfl⟩
      simpa [brSig, hj, brRep, hi] using zero
    simpa [brSig, hj] using zero
  apply (Set.finite_range (fun z : B → B → F => fun i j => (z i j).val)).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨fun i j => ⟨_, h x hx i j⟩, rfl⟩

private theorem brRepStep (R : RootData cs I) (x : W) (i j : B) (hj : j ∈ T) :
    brRep R T (x * cs.simple j) i =
      brRep R T x i - (2 * brSig R T x i j) • simpleVec j := by
  by_cases hi : i ∈ T
  · simp only [brSig, if_pos hj, brRep, if_pos hi, mul_inv_rev, CoxeterSystem.inv_simple,
      brAct, R.action]
  simp [brSig, hj, brRep, hi]

private theorem brStable (R : RootData cs I) (h : brSig R T x = brSig R T y)
    (j : B) (hj : j ∈ T) :
    brSig R T (x * cs.simple j) = brSig R T (y * cs.simple j) ∧
    brRep R T (x * cs.simple j) - brRep R T x =
      brRep R T (y * cs.simple j) - brRep R T y := by
  constructor
  · funext i k
    by_cases hk : k ∈ T
    · have he := congrFun (congrFun h i) k
      simp only [brSig, if_pos hk] at he
      rw [brSig, brSig, if_pos hk, if_pos hk, brRepStep R x i j hj,
        brRepStep R y i j hj, h, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, he]
    simp [brSig, hk]
  · funext i
    simp only [Pi.sub_apply, brRepStep R _ i j hj, h]
    abel


private theorem brLattice {A : Type} [AddCommGroup A] [Module.IsTorsionFree ℤ A]
    (F : Set A) (hf : F.Finite) :
    ∃ (d : ℕ) (f : A → Fin d → ℤ), Set.InjOn f (Submodule.span ℤ F : Set A) ∧
      ∀ x ∈ Submodule.span ℤ F, ∀ y ∈ F, f (x + y) = f x + f y := by
  classical
  let P := Submodule.span ℤ F
  letI : Module.Finite ℤ P := Module.Finite.of_fg (Submodule.fg_span hf)
  have hgen := (Module.Finite.fg_top (R := ℤ) (M := P))
  obtain ⟨G,hG,hspan⟩ := Submodule.fg_def.mp hgen
  letI : Fintype G := hG.fintype
  have hg : Submodule.span ℤ (Set.range (Subtype.val : G → P)) = ⊤ := by
    rw [Subtype.range_coe]; exact hspan
  letI : Module.Free ℤ P := Module.free_of_finite_type_torsion_free hg
  let e := (Module.finBasis ℤ P).equivFun
  let f := fun x : A => if hx : x ∈ P then e ⟨x, hx⟩ else 0
  refine ⟨_, f, ?_, ?_⟩
  · intro x hx y hy h
    change x ∈ P at hx
    change y ∈ P at hy
    simp only [f, dif_pos hx, dif_pos hy] at h
    exact congrArg Subtype.val (e.injective h)
  · intro x hx y hy
    change x ∈ P at hx
    have hy' : y ∈ P := Submodule.subset_span hy
    simp only [f, dif_pos hx, dif_pos hy', dif_pos (P.add_mem hx hy'), ← map_add]
    rfl

private theorem brEncode (R : RootData cs I) (hs : brSmall R T) (hends : brEnds cs I T) :
    Nonempty (Chart cs I T) := by
  classical
  let S := brSig R T '' (Par cs T : Set W)
  letI : Fintype S := (brSigFinite R hs).fintype
  let n := Fintype.card S
  let e : S ≃ Fin n := Fintype.equivFin S
  have hrep (s : Fin n) : ∃ x ∈ Par cs T, brSig R T x = (e.symm s).val :=
    (e.symm s).property
  choose rep hmem hr using hrep
  let idx (x : W) : Fin n := if hx : x ∈ Par cs T then e ⟨_, x, hx, rfl⟩ else
    e ⟨_, 1, (Par cs T).one_mem, rfl⟩
  have heq (x : W) (hx : x ∈ Par cs T) : brSig R T x = brSig R T (rep (idx x)) := by
    rw [hr]
    simp only [idx, dif_pos hx, Equiv.symm_apply_apply]
  let d := fun p : Fin n × B => brRep R T (rep p.1 * cs.simple p.2) - brRep R T (rep p.1)
  let raw := fun x => brRep R T x - brRep R T 1
  have step (x : W) (hx : x ∈ Par cs T) (j : B) (hj : j ∈ T) :
      idx (x * cs.simple j) = idx (rep (idx x) * cs.simple j) ∧
        raw (x * cs.simple j) = raw x + d (idx x, j) := by
    obtain ⟨h₁,h₂⟩ := brStable R (heq x hx) j hj
    constructor
    · have hx' := (Par cs T).mul_mem hx (brSimple cs hj)
      have hr' := (Par cs T).mul_mem (hmem (idx x)) (brSimple cs hj)
      rw [show idx (x * cs.simple j) = e ⟨_, _, hx', rfl⟩ by simp only [idx, dif_pos hx']]
      rw [show idx (rep (idx x) * cs.simple j) = e ⟨_, _, hr', rfl⟩ by
        exact dif_pos hr']
      exact congrArg e (Subtype.ext h₁)
    · change _ = _ + (brRep R T (rep (idx x) * cs.simple j) - brRep R T (rep (idx x)))
      rw [← h₂]
      unfold raw
      abel
  let P := Submodule.span ℤ (Set.range d)
  have inP (x : W) (hx : x ∈ Par cs T) : raw x ∈ P := by
    obtain ⟨q, hq, rfl, hcost⟩ := R.optimal x
    clear hcost
    induction q using List.reverseRecOn with
    | nil => simp [raw, CoxeterSystem.wordProd_nil]
    | append_singleton q j ih =>
      have hletters : InLetters T (q ++ [j]) := by
        exact (R.restricted _ _ hq).mp hx
      have hj := hletters j (by simp)
      have hx' := (R.restricted T q (brLeft hq)).mpr
        (fun i hi => hletters i (List.mem_append_left _ hi))
      rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil,
        mul_one, (step _ hx' j hj).2]
      exact P.add_mem (ih (brLeft hq) hx') (Submodule.subset_span (Set.mem_range_self _))
  obtain ⟨dim, f, hinj, hadd⟩ := brLattice _ (Set.finite_range d)
  refine ⟨{ dim := dim
            n := n
            code := fun x => (idx x, f (raw x))
            injective := ?_
            next := fun i j => idx (rep i * cs.simple j)
            delta := fun i j => f (d (i, j))
            change := ?_
            inside := ?_
            ends := hends }⟩
  · intro x hx y hy hxy
    have hr' : raw x = raw y := hinj (inP x hx) (inP y hy) (congrArg Prod.snd hxy)
    have he := sub_left_inj.mp hr'
    apply brDetect R hx hy
    intro i hi
    simpa only [brRep, if_pos hi] using congrFun he i
  · intro x hx j hj
    have h := step x hx j hj
    exact Prod.ext h.1 (by
      change f (raw (x * cs.simple j)) = f (raw x) + f (d (idx x, j))
      rw [h.2, hadd _ (inP _ hx) _ (Set.mem_range_self _)])
  · intro x hx
    obtain ⟨q, hq, eq, hcost⟩ := R.optimal x
    exact ⟨q, (R.restricted _ q hq).mp (eq.symm ▸ hx), eq, hcost⟩


private theorem brWallAct (R : RootData cs I) (hr : Wall cs r) (v : B → ℝ) :
    R.act r v = v - (2 * R.form v (R.root r)) • R.root r := by
  obtain ⟨x,s,rfl⟩ := hr
  have h : R.act x (simpleVec s) = R.root (x * cs.simple s * x⁻¹) ∨
      R.act x (simpleVec s) = - R.root (x * cs.simple s * x⁻¹) := by
    rw [← R.simple]
    exact R.conjugate _ _ (brSimpleWall cs s)
  have eq : R.act x (R.act x⁻¹ v) = v := by
    rw [← brAct, mul_inv_cancel, map_one]
    rfl
  rw [brAct, brAct, R.action, map_sub, map_smul, ← R.invariant x (R.act x⁻¹ v) (simpleVec s), eq]
  rcases h with h | h <;> simp [h]

private theorem brRootInj (R : RootData cs I) {s : W} (hr : Wall cs r) (hs : Wall cs s)
    (he : R.root r = R.root s) : r = s := by
  have act (w : B → ℝ) : R.act r w = R.act s w := by rw [brWallAct R hr, brWallAct R hs, he]
  have all (w : W) : w ∈ Par cs Finset.univ := by
    obtain ⟨u,hu,rfl,_⟩ := R.optimal w
    exact (R.restricted _ u hu).mpr fun _ _ => Finset.mem_univ _
  apply inv_injective
  apply brDetect R (all r⁻¹) (all s⁻¹)
  intro i _
  rw [inv_inv, inv_inv, act]

private def brSupp (T : Finset B) (w : B → ℝ) : Prop := ∀ i, i ∉ T → w i = 0

private theorem brExpand (R : RootData cs I) (x y : B → ℝ) :
    R.form x y = ∑ i, x i * R.form (simpleVec i) y := by
  have he : ∑ i, x i • simpleVec i = x := by
    ext j
    simp [Finset.sum_apply, simpleVec, Pi.single_apply]
  conv => lhs; rw [← he]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

private theorem brExpandR (R : RootData cs I) (x y : B → ℝ) :
    R.form x y = ∑ i, y i * R.form x (simpleVec i) := by
  rw [R.symm, brExpand R]
  exact Finset.sum_congr rfl fun i _ => by rw [R.symm (simpleVec i)]

private def brRad (R : RootData cs I) (T : Finset B) (x : B → ℝ) : Prop :=
  brSupp T x ∧ ∀ j ∈ T, R.form x (simpleVec j) = 0

private def brFlat (R : RootData cs I) (T : Finset B) : Prop :=
  T.Nonempty ∧ ∃ d : B → ℝ, brRad R T d ∧ (∀ i ∈ T, 0 < d i) ∧
    ∀ x, brRad R T x → ∃ a : ℝ, x = a • d

private theorem brPS (R : RootData cs I) {d : B → ℝ} (hd : brRad R T d)
    (hp : ∀ i ∈ T, 0 < d i) (x : B → ℝ) (hx : brSupp T x) :
    0 ≤ R.form x x := by
  let y : B → ℝ := fun i => x i / d i
  have he (i : B) : x i = d i * y i := by
    by_cases hi : i ∈ T
    · exact (mul_div_cancel₀ _ (hp i hi).ne').symm
    · rw [hx i hi, hd.1 i hi, zero_mul]
  have nn (i : B) : 0 ≤ d i := by
    by_cases hi : i ∈ T
    · exact (hp i hi).le
    · exact (hd.1 i hi).ge
  let f (i j : B) := d i * y i ^ 2 * (d j * R.form (simpleVec i) (simpleVec j))
  have hf : ∑ i, ∑ j, f i j = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    unfold f
    rw [← Finset.mul_sum, ← brExpandR R]
    by_cases hi : i ∈ T
    · rw [R.symm (simpleVec i) d, hd.2 _ hi, mul_zero]
    · rw [hd.1 i hi, zero_mul, zero_mul]
  have bound : (∑ i, ∑ j, (f i j + f j i)) ≤
      ∑ i, ∑ j, 2 * (x i * (x j * R.form (simpleVec i) (simpleVec j))) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    unfold f
    rw [he i, he j, R.symm (simpleVec j) (simpleVec i)]
    by_cases hij : i = j
    · subst j
      exact le_of_eq (by ring)
    have h := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (nn i) (nn j)) (sq_nonneg (y i - y j))) (R.offDiag i j hij)
    linarith only [h]
  simp only [Finset.sum_add_distrib] at bound
  rw [Finset.sum_comm (f := fun i j => f j i), hf, zero_add] at bound
  have eq : (∑ i, ∑ j, 2 * (x i * (x j * R.form (simpleVec i) (simpleVec j)))) =
      2 * R.form x x := by
    rw [brExpand R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [brExpandR R, Finset.mul_sum, Finset.mul_sum]
  rw [eq] at bound
  linarith

private theorem brFlatSmall (R : RootData cs I) (ht : brFlat R T) : brSmall R T := by
  obtain ⟨_,d,hd,hp,_⟩ := ht
  intro r hr hrt j hj
  let a := R.form (R.root r) (simpleVec j)
  have ps := brPS R hd hp (R.root r - a • simpleVec j) (by
    intro i hi
    have hne : i ≠ j := by rintro rfl; contradiction
    simp [(R.rootSupport _ hr T).mp hrt i hi, simpleVec, Pi.single_apply, hne, Ne.symm hne])
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    (R.positive r hr).2, R.diag, R.symm (simpleVec j) (R.root r)] at ps
  change |a| ≤ 1
  unfold a at ps ⊢
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (R.form (R.root r) (simpleVec j) - 1),
    sq_nonneg (R.form (R.root r) (simpleVec j) + 1)]


private noncomputable def brPerp (R : RootData cs I) (T : Finset B) : Finset B := by
  classical
  exact Finset.univ.filter fun i => i ∉ T ∧ ∀ j ∈ T, R.form (simpleVec i) (simpleVec j) = 0

private theorem brMemPerp (R : RootData cs I) (i : B) :
    i ∈ brPerp R T ↔ i ∉ T ∧ ∀ j ∈ T, R.form (simpleVec i) (simpleVec j) = 0 := by
  classical
  simp [brPerp]

private theorem brOrth (R : RootData cs I) (T : Finset B) :
    Disjoint T (brPerp R T) ∧ brComm cs T (brPerp R T) := by
  refine ⟨Finset.disjoint_left.mpr fun i hi h => ((brMemPerp R _).mp h).1 hi, brCommAll ?_⟩
  intro i hi j hj
  exact (brOrthComm R j i (((brMemPerp R _).mp hj).2 i hi)).symm

private theorem brOff (R : RootData cs I) {d : B → ℝ} (hd : brRad R T d)
    (hp : ∀ i ∈ T, 0 < d i) (hr : Wall cs r) (ho : r ∉ Par cs (T ∪ brPerp R T)) :
    R.form d (R.root r) < 0 := by
  have neg (i : B) (hi : i ∉ T) (j : B) :
      d j * R.form (simpleVec i) (simpleVec j) ≤ 0 := by
    by_cases hj : j ∈ T
    · have hn : i ≠ j := by rintro rfl; contradiction
      exact mul_nonpos_of_nonneg_of_nonpos (hp j hj).le (R.offDiag _ _ hn)
    rw [hd.1 _ hj, zero_mul]
  rw [R.symm, brExpand R]
  apply Finset.sum_neg'
  · intro i _
    refine mul_nonpos_of_nonneg_of_nonpos ((R.positive r hr).1 i) ?_
    by_cases hi : i ∈ T
    · rw [R.symm, hd.2 i hi]
    rw [brExpandR R]
    exact Finset.sum_nonpos fun j _ => neg i hi j
  · rw [R.rootSupport _ hr] at ho
    push Not at ho
    obtain ⟨i, hi, he⟩ := ho
    have hi' : i ∉ T := fun h => hi (Finset.mem_union_left _ h)
    have hh : ¬ ∀ j ∈ T, R.form (simpleVec i) (simpleVec j) = 0 :=
      fun h => hi (Finset.mem_union_right _ ((brMemPerp R _).mpr ⟨hi',h⟩))
    push Not at hh
    obtain ⟨j,hj,hij⟩ := hh
    have hn : i ≠ j := by rintro rfl; contradiction
    refine ⟨i, Finset.mem_univ _, mul_neg_of_pos_of_neg
      (lt_of_le_of_ne ((R.positive r hr).1 i) (Ne.symm he)) ?_⟩
    rw [brExpandR R]
    exact Finset.sum_neg' (fun k _ => neg i hi' k) ⟨j, Finset.mem_univ _,
      mul_neg_of_pos_of_neg (hp j hj) (lt_of_le_of_ne (R.offDiag _ _ hn) hij)⟩

private def brBoundType (R : RootData cs I) (T : Finset B) :=
  (↥T → ↥(brVals R)) × ↥(brVals R)

private noncomputable def brBound (R : RootData cs I) (T : Finset B) : ℕ :=
  Nat.card (brBoundType R T)

private theorem brPack (R : RootData cs I) (hT : brFlat R T) (Y : Set W)
    (hy : ∀ t ∈ Y, Wall cs t ∧ t ∈ Par cs T) (f : (B → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ t ∈ Y, f (R.root t) ∈ brVals R)
    (hinj : ∀ v, brRad R T v → f v = 0 → v = 0) :
    Y.Finite ∧ Y.ncard ≤ brBound R T := by
  classical
  letI : Fintype (brVals R) := (brValsFin R).fintype
  letI : Fintype (brBoundType R T) := by unfold brBoundType; infer_instance
  let code : Y → brBoundType R T := fun t =>
    (fun j => ⟨_, brPair R (brFlatSmall R hT) (hy _ t.property).1 (hy _ t.property).2 j j.property⟩,
     ⟨_, hf _ t.property⟩)
  have hi : Function.Injective code := by
    intro s t h
    obtain ⟨hs, hst⟩ := hy _ s.property
    obtain ⟨ht, htt⟩ := hy _ t.property
    apply Subtype.ext
    apply brRootInj R hs ht
    apply sub_eq_zero.mp
    apply hinj
    · constructor
      · intro i hi
        simp [(R.rootSupport _ hs T).mp hst i hi, (R.rootSupport _ ht T).mp htt i hi]
      · intro i hi
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
        exact congrArg (fun p : brBoundType R T => (p.1 ⟨i,hi⟩).val) h
    · rw [map_sub, sub_eq_zero]
      exact congrArg (fun p : brBoundType R T => p.2.val) h
  have hfin : Finite Y := Finite.of_injective code hi
  exact ⟨Set.toFinite Y, by
    rw [brBound, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective code hi⟩

private theorem brWideFlat (R : RootData cs I) (hT : brFlat R T) :
    brWide cs T (T ∪ brPerp R T) (brBound R T) := by
  intro r hr ho
  let Y := {t | Wall cs t ∧ t ∈ Par cs T ∧ meetWall cs r t}
  have hy : ∀ t ∈ Y, Wall cs t ∧ t ∈ Par cs T := fun _ h => ⟨h.1, h.2.1⟩
  have hp : ∀ t ∈ Y, R.form (R.root r) (R.root t) ∈ brVals R := by
    intro t ht
    exact Or.inr (Or.inr (Or.inr ⟨(R.crossing _ _ hr ht.1).mp ht.2.2, r, t, hr, ht.1, rfl⟩))
  have hinj : ∀ v, brRad R T v → R.form (R.root r) v = 0 → v = 0 := by
    obtain ⟨_,d,hd,hp',he⟩ := hT
    intro v hv heq
    obtain ⟨a,rfl⟩ := he _ hv
    rw [map_smul, smul_eq_mul, R.symm] at heq
    rw [(mul_eq_zero.mp heq).resolve_right (brOff R hd hp' hr ho).ne, zero_smul]
  have h := brPack R hT Y hy _ hp hinj
  exact ⟨Y,h.1,h.2,fun _ ht ha hb => ⟨ht,ha,hb⟩⟩

private theorem brChart (R : RootData cs I) (hT : brFlat R T) :
    Nonempty (Chart cs I T) :=
  brEncode R (brFlatSmall R hT)
    (brProveEnds R (brOrth R T).1 (brOrth R T).2 (brWideFlat R hT))

private theorem brLength (R : RootData cs I) (hT : brFlat R T) (hu : Reduced cs u)
    (ht : InLetters T u) {i : B} (hi : i ∈ T) (hni : i ∉ u) :
    u.length ≤ brBound R T := by
  let Y := crossed cs u
  have hy : ∀ t ∈ Y, Wall cs t ∧ t ∈ Par cs T := fun _ h => ⟨brWall h, brStepsPar ht h⟩
  let f : (B → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have hf : ∀ t ∈ Y, f (R.root t) ∈ brVals R := by
    intro t h
    have h' : InLetters (T.erase i) u := fun b hb =>
      Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, ht _ hb⟩
    exact Or.inl ((R.rootSupport _ (brWall h) _).mp (brStepsPar h' h) i (Finset.notMem_erase _ _))
  have hinj : ∀ v, brRad R T v → f v = 0 → v = 0 := by
    obtain ⟨_,d,_,hp,he⟩ := hT
    intro v hv heq
    obtain ⟨a,rfl⟩ := he _ hv
    change a * d i = 0 at heq
    rw [(mul_eq_zero.mp heq).resolve_right (hp _ hi).ne', zero_smul]
  have h := (brPack R hT Y hy f hf hinj).2
  have eq : Y.ncard = u.length := by
    have e := brSepSize R hu (1 : W)
    rw [brSepEq R hu] at e
    simpa [Y] using e
  exact eq ▸ h

private noncomputable def brD (R : RootData cs I) : ℕ := Finset.univ.sup (brBound R)

private theorem brLong (R : RootData cs I) (hT : brFlat R T) (hu : Reduced cs u)
    (ht : InLetters T u) (hl : brD R < u.length) : ∀ i ∈ T, i ∈ u := by
  intro i hi
  by_contra hn
  exact hl.not_ge ((brLength R hT hu ht hi hn).trans
    (Finset.le_sup (f := brBound R) (Finset.mem_univ T)))

private theorem brOverlap (R : RootData cs I) (hT : brFlat R T) (hU : brFlat R U)
    (hne : T ≠ U) (hu : Reduced cs u) (ht : InLetters T u) (hv : InLetters U u) :
    u.length ≤ brD R := by
  by_contra! hl
  apply hne
  ext i
  exact ⟨fun hi => hv _ (brLong R hT hu ht hl _ hi),
         fun hi => ht _ (brLong R hU hu hv hl _ hi)⟩


private def brR (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => d * brR d n + 1

private theorem brPigeon {A L : Type} [Fintype A] [DecidableEq A]
    (f : L → A) (xs : List L) (m : ℕ)
    (h : Fintype.card A * m < xs.length) :
    ∃ i, m < (xs.filter (fun x => f x = i)).length := by
  have hs (l : List L) :
      ∑ i, (l.filter (fun x => f x = i)).length = l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have he (i : A) :
          ((x :: l).filter (fun t => f t = i)).length =
          (l.filter (fun t => f t = i)).length + if f x = i then 1 else 0 := by
        by_cases hi : f x = i <;> simp [hi]
      simp only [he, Finset.sum_add_distrib, ih]
      simp
  by_contra! hn
  apply h.not_ge
  rw [← hs xs]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hn i).trans
    (by simp)

private theorem brRamsey {A L : Type} [Fintype A] [Nonempty A]
    (f : L → L → A) (n : ℕ) (w : A → ℕ) (hw : ∑ i, w i ≤ n)
    (xs : List L) (hl : brR (Fintype.card A) n < xs.length) :
    ∃ i, ∃ l : List L, l.Sublist xs ∧ l.length = w i ∧
      l.Pairwise (fun x y => f x y = i) := by
  classical
  induction n generalizing xs w with
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty A›
    have h := (Finset.single_le_sum (f := w) (fun a _ => Nat.zero_le _) (Finset.mem_univ i)).trans hw
    exact ⟨i, [], List.nil_sublist _, (Nat.eq_zero_of_le_zero h).symm, List.Pairwise.nil⟩
  | succ n ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      rw [brR, List.length_cons, Nat.succ_lt_succ_iff] at hl
      obtain ⟨i, hi⟩ := brPigeon (f x) xs _ hl
      by_cases hz : w i = 0
      · exact ⟨i, [], List.nil_sublist _, hz.symm, List.Pairwise.nil⟩
      let v : A → ℕ := fun j => if i = j then w j - 1 else w j
      have hsum : ∑ j, v j ≤ n := by
        have he (j : A) : w j = v j + if i = j then 1 else 0 := by
          by_cases h : i = j
          · subst j; simp [v]; omega
          · simp [v, h]
        have heq : ∑ j, w j = (∑ j, v j) + 1 := by
          calc
            _ = ∑ j, (v j + if i = j then 1 else 0) :=
              Finset.sum_congr rfl (fun j _ => he j)
            _ = _ := by simp [Finset.sum_add_distrib]
        omega
      obtain ⟨j, l, sub, len, hp⟩ := ih v hsum _ hi
      have sub' : l.Sublist xs := sub.trans (List.filter_sublist)
      by_cases he : i = j
      · subst j
        refine ⟨i, x :: l, sub'.cons₂ _, ?_, List.pairwise_cons.mpr ⟨?_,hp⟩⟩
        · simp only [List.length_cons, len, v, if_true]; omega
        · intro y hy
          simpa using (List.mem_filter.mp (sub.subset hy)).2
      · exact ⟨j, l, sub'.cons _, by simpa [v,he] using len, hp⟩

omit [Fintype B] [DecidableEq B] in
private theorem brCrossFin (cs : CoxeterSystem M W) (q : List B) :
    (crossed cs q).Finite := by
  classical
  exact (Finset.finite_toSet (steps cs q).toFinset).subset fun _ h => List.mem_toFinset.mpr h

private theorem brPick (R : RootData cs I) (hq : Reduced cs q) (X : Set W)
    (hx : X ⊆ crossed cs q) :
    ∃ l : List W, l.Sublist (steps cs q) ∧ l.length = X.ncard ∧ ∀ x ∈ l, x ∈ X := by
  classical
  let l := (steps cs q).filter (fun x => x ∈ X)
  have he : (↑l.toFinset : Set W) = X := by
    ext x
    simp only [Finset.mem_coe, List.mem_toFinset, l, List.mem_filter, decide_eq_true_eq]
    exact and_iff_right_of_imp (fun h => hx h)
  refine ⟨l, List.filter_sublist, ?_, fun x h => by simpa [← he] using h⟩
  rw [← he, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((R.distinct q hq).filter _)]

private def brChain {A : Type} (cs : CoxeterSystem M W) (f : W → W → A)
    (a : ℕ) (q : List B) (X : Set W) (b : W) : Prop :=
  ∃ p s : List W, p.length = a ∧ s.length = a ∧
    (p ++ b :: s).Sublist (steps cs q) ∧ (∀ t ∈ p ++ b :: s, t ∈ X) ∧
    ∃ i, (p ++ b :: s).Pairwise (fun r t => f r t = i)

private theorem brChainMem {A : Type} {f : W → W → A} {a : ℕ} {X : Set W} {b : W}
    (h : brChain cs f a q X b) : b ∈ X := by
  obtain ⟨p,s,_,_,_,hm,_⟩ := h
  exact hm b (by simp)

private theorem brChainMono {A : Type} {f : W → W → A} {a : ℕ} {X Y : Set W} {b : W}
    (h : brChain cs f a q X b) (he : X ⊆ Y) : brChain cs f a q Y b := by
  obtain ⟨p,s,hl,hr,hs,hm,hp⟩ := h
  exact ⟨p,s,hl,hr,hs, fun t ht => he (hm t ht),hp⟩

private def brCenter {A : Type} (cs : CoxeterSystem M W) (f : W → W → A)
    (a : ℕ) (q : List B) (X : Set W) : Set W := {b | brChain cs f a q X b}

private def brLoss (A : Type) [Fintype A] (a : ℕ) :=
  brR (Fintype.card A) (∑ _i : A, (a + (a + 1)))

private theorem brChainLoss {A : Type} [Fintype A] [Nonempty A]
    (R : RootData cs I) (f : W → W → A) (a : ℕ) (hq : Reduced cs q)
    (X : Set W) (hx : X ⊆ crossed cs q) :
    (X \ brCenter cs f a q X).ncard ≤ brLoss A a := by
  by_contra! h
  obtain ⟨l,hsub,hsize,hmem⟩ := brPick R hq (X \ brCenter cs f a q X)
    (fun _ h => hx h.1)
  rw [← hsize] at h
  obtain ⟨i,t,ht,hs,hp⟩ := brRamsey f _ (fun _ => a + (a + 1)) (le_refl _) l h
  have he : ∃ p b s, t = p ++ b :: s ∧ p.length = a ∧ s.length = a := by
    have hd : (t.drop a).length = a + 1 := by rw [List.length_drop]; omega
    have ht' := List.take_append_drop a t
    cases hdrop : t.drop a with
    | nil => simp [hdrop] at hd
    | cons b s =>
      rw [hdrop] at ht' hd
      exact ⟨_,b,s,ht'.symm,by rw [List.length_take]; omega, Nat.succ.inj hd⟩
  obtain ⟨p,b,s,rfl,hl,hr⟩ := he
  exact (hmem b (ht.subset (by simp))).2
    ⟨p,s,hl,hr,ht.trans hsub,fun t h => (hmem _ (ht.subset h)).1,i,hp⟩


omit [Fintype B] [DecidableEq B] in
private theorem brInApp : InLetters T (u ++ v) ↔ InLetters T u ∧ InLetters T v := by
  simp only [InLetters, List.mem_append, or_imp, forall_and]

omit [Fintype B] [DecidableEq B] in
private theorem brInCons {i : B} : InLetters T (i :: u) ↔ i ∈ T ∧ InLetters T u := by
  simp [InLetters]

omit [Fintype B] [DecidableEq B] in
private theorem brBreak (hu : ¬ InLetters T u) :
    ∃ p b q, u = p ++ b :: q ∧ InLetters T p ∧ b ∉ T := by
  induction u with
  | nil => exact False.elim (hu (by simp [InLetters]))
  | cons i u ih =>
    by_cases hi : i ∈ T
    · obtain ⟨p,b,q,rfl,hp,hb⟩ := ih (fun h => hu (brInCons.mpr ⟨hi,h⟩))
      exact ⟨i :: p,b,q,rfl,brInCons.mpr ⟨hi,hp⟩,hb⟩
    exact ⟨[],i,u,rfl,by simp [InLetters],hi⟩

omit [Fintype B] [DecidableEq B] in
private theorem brWordPar (cs : CoxeterSystem M W) (hu : InLetters T u) :
    cs.wordProd u ∈ Par cs T := by
  induction u with
  | nil => rw [CoxeterSystem.wordProd_nil]; exact (Par cs T).one_mem
  | cons i u ih =>
    rw [CoxeterSystem.wordProd_cons]
    exact (Par cs T).mul_mem (brSimple cs (brInCons.mp hu).1) (ih (brInCons.mp hu).2)

private def brProj (T : Finset B) (u : List B) := u.filter (fun i => i ∈ T)

private theorem brOrder (hc : brComm cs T V) (hd : Disjoint T V) (hu : InLetters (T ∪ V) u) :
    cs.wordProd u = cs.wordProd (brProj T u ++ brProj V u) ∧
    u.length = (brProj T u ++ brProj V u).length := by
  have ht (w : List B) : InLetters T (brProj T w) := by
    intro i hi
    simpa using (List.mem_filter.mp hi).2
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := brInCons.mp hu
    obtain ⟨he,hl⟩ := ih hu
    rw [CoxeterSystem.wordProd_cons, he, List.length_cons, hl]
    rcases Finset.mem_union.mp hi with h | h
    · have hn := Finset.disjoint_left.mp hd h
      simp [brProj,h,hn,CoxeterSystem.wordProd_cons]
    · have hn := Finset.disjoint_right.mp hd h
      have eq : Commute (cs.wordProd (brProj T u)) (cs.simple i) :=
        hc _ (brWordPar cs (ht u)) _ (brSimple cs h)
      unfold brProj at *
      simp [h,hn,CoxeterSystem.wordProd_append,CoxeterSystem.wordProd_cons,
        ← mul_assoc, eq.eq, Nat.add_assoc]

private theorem brProjReduced (hc : brComm cs T V) (hd : Disjoint T V)
    (hu : InLetters (T ∪ V) u) (hr : Reduced cs u) : Reduced cs (brProj T u) := by
  obtain ⟨he,hl⟩ := brOrder hc hd hu
  apply brLeft (v := brProj V u)
  intro w hw
  rw [← hl]
  exact hr _ (hw.trans he.symm)

private theorem brMaxLetter (R : RootData cs I) (hT : brFlat R T)
    (hu : InLetters (T ∪ brPerp R T) u) (hr : Reduced cs u)
    (hl : brD R < (brProj T u).length) {i : B} (hi : i ∈ T) : i ∈ u :=
  (List.mem_filter.mp (brLong R hT
    (brProjReduced (brOrth R T).2 (brOrth R T).1 hu hr)
    (fun _ h => by simpa using (List.mem_filter.mp h).2) hl i hi)).1

private theorem brFactor (R : RootData cs I) {x y : List B}
    (h : x ++ u ++ y ∈ R.words) : u ∈ R.words := R.factors x u y h

private theorem brLex (R : RootData cs I) {i j : B}
    (h : (i :: u) ++ [j] ∈ R.words)
    (hc : Commute (cs.wordProd (i :: u)) (cs.simple j)) :
    ¬ R.order j < R.order i := by
  intro hl
  apply (R.best _ h).2 (j :: i :: u) _ _ (List.Lex.rel hl)
  · simpa only [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_nil, mul_one] using hc.symm.eq
  · simp

private theorem brNoMix (R : RootData cs I) {i : B} (hi : i ∈ T)
    (hm : ∀ j ∈ T, R.order j ≤ R.order i)
    (hw : i :: u ∈ R.words) (hu : InLetters (T ∪ brPerp R T) u)
    {b : B} {p s : List B} (he : u = p ++ b :: s) (hb : b ∉ T)
    (hs : ∃ j ∈ s, j ∈ T) : False := by
  have hnot : ¬ InLetters T (p ++ [b]) := fun h => hb (h _ (by simp))
  obtain ⟨l,c,m,hl,hlt,hc⟩ := brBreak hnot
  have eq : u = l ++ c :: (m ++ s) := by
    rw [he, ← List.singleton_append, ← List.append_assoc, hl, List.append_assoc,
      List.cons_append]
  rw [eq] at hu hw
  obtain ⟨_,hc',hr⟩ := (brInApp.mp hu).imp_right brInCons.mp
  have hcv := (Finset.mem_union.mp hc').resolve_left hc
  have hw' : (i :: l) ++ [c] ∈ R.words := by
    apply R.factors [] _ (m ++ s)
    simpa using hw
  have hcge := le_of_not_gt (brLex R hw'
    ((brOrth R T).2 _ (brWordPar cs (brInCons.mpr ⟨hi,hlt⟩)) _ (brSimple cs hcv)))
  have hcg : R.order i < R.order c := hcge.lt_of_ne (fun h => hc (R.order.injective h ▸ hi))
  have hnot' : ¬ InLetters (brPerp R T) (m ++ s) := by
    obtain ⟨j,hj,hjt⟩ := hs
    exact fun h => ((brMemPerp R j).mp (h _ (List.mem_append_right _ hj))).1 hjt
  obtain ⟨l',j,t,hj,hlv,hjv⟩ := brBreak hnot'
  rw [hj] at hr hw
  have hjt := (Finset.mem_union.mp (hr j (by simp))).resolve_right hjv
  have hw'' : (c :: l') ++ [j] ∈ R.words := by
    apply R.factors (i :: l) _ t
    simpa using hw
  exact brLex R hw'' (((brOrth R T).2 _ (brSimple cs hjt) _
    (brWordPar cs (brInCons.mpr ⟨hcv,hlv⟩))).symm) ((hm _ hjt).trans_lt hcg)

private theorem brPure (R : RootData cs I) (hT : brFlat R T)
    {p l s : List B} (hw : p ++ l ++ s ∈ R.words)
    (hu : InLetters (T ∪ brPerp R T) (p ++ l ++ s))
    (hp : brD R < (brProj T p).length) (hs : brD R < (brProj T s).length) :
    InLetters T l := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image T R.order hT.1
  obtain ⟨hpl,hs'⟩ := brInApp.mp hu
  have hr := (R.best _ hw).1
  have hip := brMaxLetter R hT (brInApp.mp hpl).1 (brLeft (brLeft hr)) hp hi
  have his := brMaxLetter R hT hs' (brRight hr) hs hi
  obtain ⟨a,d,rfl⟩ := List.mem_iff_append.mp hip
  intro b hb
  obtain ⟨e,f,rfl⟩ := List.mem_iff_append.mp hb
  by_contra hn
  have hw' : i :: (d ++ e ++ b :: (f ++ s)) ∈ R.words := by
    apply R.factors a _ []
    simpa only [List.append_assoc,List.cons_append,List.append_nil] using hw
  have hu' : InLetters (T ∪ brPerp R T) (d ++ e ++ b :: (f ++ s)) := by
    have he : InLetters (T ∪ brPerp R T) (a ++ i :: (d ++ e ++ b :: (f ++ s))) := by
      simpa only [List.append_assoc,List.cons_append] using hu
    exact (brInCons.mp (brInApp.mp he).2).2
  exact brNoMix R hi hm hw' hu' (p := d ++ e) (s := f ++ s)
    rfl hn ⟨i,List.mem_append_right _ his,hi⟩

private theorem brPureCut (R : RootData cs I) (hT : brFlat R T)
    (hw : u ++ v ∈ R.words)
    (hu : InLetters (T ∪ brPerp R T) (u ++ v))
    (hl : brD R + brD R + 2 ≤ (brProj T u).length)
    (hr : brD R + brD R + 2 ≤ (brProj T v).length) :
    Straddled {T | brFlat R T} (brD R) u v := by
  let k := brD R + 1
  let p := u.take (u.length - k)
  let l := u.drop (u.length - k)
  let r := v.take k
  let s := v.drop k
  have eu : u = p ++ l := (List.take_append_drop _ _).symm
  have ev : v = r ++ s := (List.take_append_drop _ _).symm
  have sub (w : List B) : (brProj T w).length ≤ w.length := List.length_filter_le _ _
  have ll : l.length = k := by
    have := sub u
    unfold l; rw [List.length_drop]
    unfold k; omega
  have rr : r.length = k := by
    have := sub v
    unfold r k
    rw [List.length_take]; omega
  have h : InLetters T (l ++ r) := by
    refine brPure R hT (p := p) (s := s) ?_ ?_ ?_ ?_
    · rw [eu, ev] at hw
      simpa only [List.append_assoc] using hw
    · rw [eu, ev] at hu
      simpa only [List.append_assoc] using hu
    · rw [eu] at hl
      simp only [brProj, List.filter_append, List.length_append] at hl
      have := sub l
      unfold brProj at *
      unfold k at ll
      omega
    · rw [ev] at hr
      simp only [brProj, List.filter_append, List.length_append] at hr
      have := sub r
      unfold brProj at *
      unfold k at rr
      omega
  exact ⟨T, hT, p,l,r,s,eu,ev,by rw [ll]; exact Nat.lt_succ_self _,
    by rw [rr]; exact Nat.lt_succ_self _, brInApp.mp h⟩


private noncomputable def brN (cs : CoxeterSystem M W) (T : Finset B) (x y : W) :=
  (brSep cs x y ∩ (Par cs T : Set W)).ncard

omit [Fintype B] [DecidableEq B] in
private theorem brNSymm (cs : CoxeterSystem M W) (T : Finset B) (x y : W) :
    brN cs T x y = brN cs T y x := by
  unfold brN
  rw [brSepSymm cs x]

omit [Fintype B] [DecidableEq B] in
private theorem brNSelf (cs : CoxeterSystem M W) (T : Finset B) (x : W) :
    brN cs T x x = 0 := by
  simp [brN,brSep]

private theorem brNLe (R : RootData cs I) (T : Finset B) (x : W)
    (h : Reduced cs u) : brN cs T x (x * cs.wordProd u) ≤ u.length :=
  (Set.ncard_le_ncard Set.inter_subset_left (brSepFinite R _ _)).trans (brSepSize R h x).le

private theorem brNSplit (R : RootData cs I) (T : Finset B) (x : W)
    (h : Reduced cs (u ++ v)) :
    brN cs T x (x * cs.wordProd (u ++ v)) =
      brN cs T x (x * cs.wordProd u) +
      brN cs T (x * cs.wordProd u) (x * cs.wordProd (u ++ v)) := by
  let a := x * cs.wordProd u
  let b := x * cs.wordProd (u ++ v)
  let P := (Par cs T : Set W)
  have hh (t : W) : (side cs t x ↔ side cs t b) → (side cs t x ↔ side cs t a) :=
    brBetween R h x t
  have he : brSep cs x b ∩ P = (brSep cs x a ∩ P) ∪ (brSep cs a b ∩ P) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_union, brSep, Set.mem_setOf_eq]
    have := hh t
    tauto
  have hd : Disjoint (brSep cs x a ∩ P) (brSep cs a b ∩ P) := by
    apply Set.disjoint_left.mpr
    intro t ht hs
    have h₁ : ¬ (side cs t x ↔ side cs t a) := ht.1
    have h₂ : ¬ (side cs t a ↔ side cs t b) := hs.1
    exact h₁ (hh t (by tauto))
  exact (congrArg Set.ncard he).trans
    (Set.ncard_union_eq hd ((brSepFinite R _ _).inter_of_left _) ((brSepFinite R _ _).inter_of_left _))

private theorem brNegSelf (R : RootData cs I) (ht : Wall cs r) : side cs r r⁻¹ := by
  rw [R.signs _ _ ht, inv_inv, brWallAct R ht, (R.positive _ ht).2, mul_one, two_smul]
  intro i
  simp only [Pi.sub_apply, Pi.add_apply]
  linarith [(R.positive _ ht).1 i]

private theorem brDepthHalf (R : RootData cs I) (ht : brFlat R T)
    (hr : Wall cs r) (ho : r ∉ Par cs (T ∪ brPerp R T))
    (hx : side cs r x) (hy : side cs r y) : brN cs T x y ≤ brBound R T := by
  obtain ⟨F,hf,hn,hm⟩ := brWideFlat R ht r hr ho
  apply le_trans _ hn
  apply Set.ncard_le_ncard _ hf
  rintro t ⟨hsep,ht⟩
  have htw : Wall cs t := by
    have h : side cs t x ∨ side cs t y := by
      change ¬ (side cs t x ↔ side cs t y) at hsep
      tauto
    rcases h with ⟨_,_,_,hh⟩ | ⟨_,_,_,hh⟩ <;> exact brWall hh
  refine hm t htw ht (brOpposite hx hy (brOne cs r) ?_ hsep (brNegSelf R htw))
  intro h
  exact ho (brParSide R (brParMono cs Finset.subset_union_left ((Par cs T).inv_mem ht)) h)

private theorem brDepth (R : RootData cs I) (ht : brFlat R T) (x : W)
    (hu : Reduced cs (u ++ v))
    (hl : brBound R T < brN cs T x (x * cs.wordProd u))
    (hr : brBound R T < brN cs T (x * cs.wordProd u) (x * cs.wordProd (u ++ v))) :
    x * cs.wordProd u ∈ Par cs (T ∪ brPerp R T) := by
  by_contra h
  obtain ⟨r, hw, ho, hy⟩ := brOutside R h
  by_cases hx : side cs r x
  · exact hl.not_ge (brDepthHalf R ht hw ho hx hy)
  · have hz : side cs r (x * cs.wordProd (u ++ v)) := by
      by_contra hz
      exact hx ((brBetween R hu x r (iff_of_false hx hz)).mpr hy)
    exact hr.not_ge (brDepthHalf R ht hw ho hy hz)

private theorem brSelect (R : RootData cs I) (T : Finset B) (x : W)
    (hq : Reduced cs q) (k : ℕ) (hk : k ≤ brN cs T x (x * cs.wordProd q)) :
    ∃ u v, q = u ++ v ∧ brN cs T x (x * cs.wordProd u) = k := by
  induction q generalizing x k with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, mul_one, brNSelf] at hk
    exact ⟨[],[],rfl,by rw [CoxeterSystem.wordProd_nil, mul_one, brNSelf]; omega⟩
  | cons b q ih =>
    change Reduced cs ([b] ++ q) at hq
    have e := brNSplit R T x hq
    have l := brNLe R T x (brLeft hq)
    change k ≤ brN cs T x (x * cs.wordProd ([b] ++ q)) at hk
    rw [e] at hk
    by_cases hz : k = 0
    · exact ⟨[],b :: q,rfl,by rw [CoxeterSystem.wordProd_nil, mul_one, brNSelf, hz]⟩
    rw [CoxeterSystem.wordProd_append, ← mul_assoc] at hk
    obtain ⟨u,v,rfl,hu⟩ := ih (x * cs.wordProd [b]) (brRight hq)
      (k - brN cs T x (x * cs.wordProd [b])) (by omega)
    refine ⟨[b] ++ u,v,rfl,?_⟩
    rw [← List.append_assoc] at hq
    rw [brNSplit R T x (brLeft hq), CoxeterSystem.wordProd_append, ← mul_assoc, hu]
    simp only [List.length_cons,List.length_nil] at l
    omega

private theorem brNZero (R : RootData cs I) (hd : Disjoint T V) (hc : brComm cs T V)
    (hx : x ∈ Par cs (T ∪ V)) (hu : InLetters V u) (hr : Reduced cs u) :
    brN cs T x (x * cs.wordProd u) = 0 := by
  have he : brSep cs x (x * cs.wordProd u) ∩ (Par cs T : Set W) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro w ⟨hsep,hw⟩
    rw [brSepEq R hr] at hsep
    obtain ⟨t,ht,rfl⟩ := hsep
    obtain ⟨a,ha,b,hb,rfl,_⟩ := brSplit R hc hx
    have hbt := (Par cs V).mul_mem ((Par cs V).mul_mem hb (brStepsPar hu ht)) ((Par cs V).inv_mem hb)
    have eq : a * b * t * (a * b)⁻¹ = b * t * b⁻¹ := by
      calc
        _ = a * (b * t * b⁻¹) * a⁻¹ := by group
        _ = _ := by rw [(hc _ ha _ hbt).eq, mul_inv_cancel_right]
    change a * b * t * (a * b)⁻¹ ∈ Par cs T at hw
    have h1 := brTrivial R hd hw (by rw [eq]; exact hbt)
    have hw' := brWall ht
    have ht1 : t = 1 := by
      calc
        _ = (a*b)⁻¹ * (a*b*t*(a*b)⁻¹) * (a*b) := by group
        _ = _ := by rw [h1]; group
    have hneg := brNegSelf R hw'
    rw [ht1,inv_one] at hneg
    exact brOne cs _ hneg
  rw [brN, he, Set.ncard_empty]

private theorem brNProj (R : RootData cs I) (ht : brFlat R T)
    (hx : x ∈ Par cs (T ∪ brPerp R T)) (hy : x * cs.wordProd u ∈ Par cs (T ∪ brPerp R T))
    (hu : Reduced cs u) :
    InLetters (T ∪ brPerp R T) u ∧ brN cs T x (x * cs.wordProd u) ≤ (brProj T u).length := by
  have hmem := (Par cs (T ∪ brPerp R T)).mul_mem ((Par cs _).inv_mem hx) hy
  rw [inv_mul_cancel_left] at hmem
  have hi := (R.restricted _ u hu).mp hmem
  refine ⟨hi,?_⟩
  obtain ⟨hd,hc⟩ := brOrth R T
  obtain ⟨he,hl⟩ := brOrder hc hd hi
  have hr : Reduced cs (brProj T u ++ brProj (brPerp R T) u) := by
    intro w hw
    rw [← hl]
    exact hu _ (hw.trans he.symm)
  have hp : InLetters T (brProj T u) := fun i h => by simpa using (List.mem_filter.mp h).2
  have hv : InLetters (brPerp R T) (brProj (brPerp R T) u) :=
    fun i h => by simpa using (List.mem_filter.mp h).2
  have hx' := (Par cs _).mul_mem hx (brParMono cs Finset.subset_union_left (brWordPar cs hp))
  rw [he, brNSplit R T x hr, CoxeterSystem.wordProd_append, ← mul_assoc,
      brNZero R hd hc hx' hv (brRight hr), Nat.add_zero]
  exact brNLe R T x (brLeft hr)


private noncomputable def brK (R : RootData cs I) (T : Finset B) :=
  brBound R T + 1 + (brD R + brD R + 2)

private theorem brStraddle (R : RootData cs I) (ht : brFlat R T)
    (hw : u ++ v ∈ R.words) (x : W)
    (hl : brK R T ≤ brN cs T x (x * cs.wordProd u))
    (hr : brK R T ≤ brN cs T (x * cs.wordProd u) (x * cs.wordProd (u ++ v))) :
    Straddled {T | brFlat R T} (brD R) u v := by
  have hq := (R.best _ hw).1
  have hx := brDepth R ht x hq (by unfold brK at hl; omega) (by unfold brK at hr; omega)
  unfold brK at hl hr
  obtain ⟨p,l,rfl,hp⟩ := brSelect R T x (brLeft hq) (brBound R T + 1) (by omega)
  have ll := brNSplit R T x (brLeft hq)
  have hxp : x * cs.wordProd p ∈ Par cs (T ∪ brPerp R T) := by
    have h := brNSplit R T x hq
    rw [List.append_assoc] at hq h hr
    have h' := brNSplit R T x hq
    apply brDepth R ht x hq <;> omega
  have he : x * cs.wordProd (p ++ l) = (x * cs.wordProd p) * cs.wordProd l := by
    rw [CoxeterSystem.wordProd_append, mul_assoc]
  have hxl := brNProj R ht hxp (he ▸ hx : x * cs.wordProd p * cs.wordProd l ∈ _)
    (brRight (brLeft hq))
  rw [← he] at hxl
  have hr' := hr
  rw [cs.wordProd_append (p ++ l) v, ← mul_assoc] at hr'
  obtain ⟨r,s,rfl,hrr⟩ := brSelect R T (x * cs.wordProd (p ++ l)) (brRight hq)
    (brD R + brD R + 2) (by omega)
  have hxr : x * cs.wordProd (p ++ l) * cs.wordProd r ∈ Par cs (T ∪ brPerp R T) := by
    have h := brNSplit R T x hq
    rw [← List.append_assoc] at hq h hr
    have h' := brNSplit R T x hq
    have h'' := brNSplit R T x (brLeft hq)
    rw [mul_assoc x, ← CoxeterSystem.wordProd_append] at hrr ⊢
    apply brDepth R ht x hq <;> omega
  have hxrr := brNProj R ht hx hxr (brLeft (brRight hq))
  have hw' : l ++ r ∈ R.words := by
    apply R.factors p _ s
    simpa only [List.append_assoc] using hw
  obtain ⟨A,hA,a,b,c,d,ea,eb,ha,hb,hb',hc'⟩ :=
    brPureCut R ht hw' (brInApp.mpr ⟨hxl.1,hxrr.1⟩)
      (by have h := hxl.2; omega) (by have h := hxrr.2; omega)
  exact ⟨A,hA,p ++ a,b,c,d ++ s,by rw [ea,List.append_assoc],
    by rw [eb,List.append_assoc],ha,hb,hb',hc'⟩


private def brBef (l : List W) (r t : W) : Prop :=
  ∃ p s, l = p ++ s ∧ r ∈ p ∧ t ∈ s

private theorem brBefPairs (l : List W) : l.Pairwise (brBef l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons b l ih =>
    refine List.pairwise_cons.mpr ⟨fun t ht => ⟨[b],l,rfl,by simp,ht⟩,ih.imp ?_⟩
    rintro r t ⟨p,s,h,hr,ht⟩
    exact ⟨b :: p,s,by rw [h]; rfl,List.mem_cons_of_mem _ hr,ht⟩

private theorem brTrans {l : List W} (hn : l.Nodup)
    (h₁ : brBef l x y) (h₂ : brBef l y z) : brBef l x z := by
  obtain ⟨p,s,rfl,hx,hy⟩ := h₁
  obtain ⟨q,t,he,hy',hz⟩ := h₂
  rcases List.append_eq_append_iff.mp he with ⟨u,hu,hs⟩ | ⟨u,hu,ht⟩
  · exact ⟨p,s,rfl,hx,by rw [hs]; exact List.mem_append_right _ hz⟩
  · have hh := (List.nodup_append.mp hn).2.2
    apply False.elim
    exact hh y (show y ∈ p by rw [hu]; exact List.mem_append_left _ hy') y hy rfl

private theorem brForced (R : RootData cs I) (hq : Reduced cs q)
    (h : Forced cs q x y) : brBef (steps cs q) x y := by
  have single (b c : W) (h' : ¬ Commute b c ∧
      ∃ l m n, steps cs q = l ++ (b :: m) ++ (c :: n)) :
      brBef (steps cs q) b c := by
    obtain ⟨_,l,m,n,he⟩ := h'
    exact ⟨_,_,he,by simp,by simp⟩
  induction h with
  | single h => exact single _ _ h
  | tail _ h ih => exact brTrans (R.distinct q hq) ih (single _ _ h)

private theorem brBefSide (R : RootData cs I) (hq : Reduced cs q)
    (h : brBef (steps cs q) x y) :
    ∃ z, side cs x z ∧ ¬ side cs y z := by
  obtain ⟨l,s,he,hx,hy⟩ := h
  let p := q.take l.length
  let t := q.drop l.length
  have heq : q = p ++ t := (List.take_append_drop _ _).symm
  have hlen : l.length ≤ q.length := by
    have := brSteps cs q
    rw [he,List.length_append] at this; omega
  have hp : (steps cs p).length = l.length := by
    rw [brSteps]; exact (List.length_take).trans (min_eq_left hlen)
  have hl : steps cs p = l := by
    have h₁ := congrArg (List.take l.length) he
    rw [heq,brAppend,List.take_left] at h₁
    rw [← hp,List.take_left] at h₁
    exact h₁
  have hnd := R.distinct q hq
  rw [he] at hnd
  rw [heq] at hq
  refine ⟨cs.wordProd p, (brSide R (brLeft hq)).mp ?_, ?_⟩
  · change x ∈ steps cs p
    rwa [hl]
  · intro h
    have h' : y ∈ steps cs p := (brSide R (brLeft hq)).mpr h
    rw [hl] at h'
    exact (List.nodup_append.mp hnd).2.2 _ h' _ hy rfl

private theorem brMeet (R : RootData cs I) (hq : Reduced cs q)
    (h : brBef (steps cs q) x y) (hz : ¬ side cs x z) (hy : side cs y z) :
    meetWall cs x y := by
  obtain ⟨w, hw, hw'⟩ := brBefSide R hq h
  obtain ⟨p,s,he,h₁,h₂⟩ := h
  have he₁ : side cs x (cs.wordProd q) :=
    (brSide R hq).mp (show x ∈ steps cs q by rw [he]; simp [h₁])
  have he₂ : side cs y (cs.wordProd q) :=
    (brSide R hq).mp (show y ∈ steps cs q by rw [he]; simp [h₂])
  intro i j
  by_cases hi : i
  · by_cases hj : j
    · exact ⟨_,iff_of_true he₁ hi,iff_of_true he₂ hj⟩
    · exact ⟨w,iff_of_true hw hi,iff_of_false hw' hj⟩
  · by_cases hj : j
    · exact ⟨z,iff_of_false hz hi,iff_of_true hy hj⟩
    · exact ⟨1,iff_of_false (brOne cs _) hi,iff_of_false (brOne cs _) hj⟩

private def brGrid (R : RootData cs I) : Prop :=
  ∃ (n a : ℕ) (f : W → W → Fin (n + 1)),
    ∀ (q : List B), Reduced cs q →
    ∀ (p s l w : List W) (b c : W),
      p.length = a → s.length = a → l.length = a → w.length = a →
      (p ++ b :: s).Sublist (steps cs q) →
      (l ++ c :: w).Sublist (steps cs q) →
      (∃ i, (p ++ b :: s).Pairwise (fun r t => f r t = i)) →
      (∃ j, (l ++ c :: w).Pairwise (fun r t => f r t = j)) →
      (∀ r ∈ p, ∀ t ∈ w, meetWall cs r t) → Forced cs q b c →
      ∃ T, brFlat R T ∧ brK R T ≤ a ∧ ∃ x : W,
        (∀ r ∈ p, x * r * x⁻¹ ∈ Par cs T) ∧ (∀ r ∈ w, x * r * x⁻¹ ∈ Par cs T)

private theorem brLower (R : RootData cs I) {p : List W} (hn : p.Nodup)
    (x : W) (hu : Reduced cs u) (hp : ∀ r ∈ p, x * r * x⁻¹ ∈ Par cs T)
    (hs : ∀ r ∈ p, r ∈ crossed cs u) :
    p.length ≤ brN cs T x (x * cs.wordProd u) := by
  classical
  let f := fun r : W => x * r * x⁻¹
  have hi : Function.Injective f := fun _ _ h => mul_left_cancel (mul_right_cancel h : x * _ = x * _)
  have he : p.length = (f '' (↑p.toFinset : Set W)).ncard := by
    rw [Set.ncard_image_of_injOn hi.injOn, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn]
  rw [he]
  apply Set.ncard_le_ncard _ ((brSepFinite R _ _).inter_of_left _)
  rintro _ ⟨r,hr,rfl⟩
  have h := List.mem_toFinset.mp hr
  rw [brSepEq R hu]
  exact ⟨⟨r,hs _ h,rfl⟩,hp _ h⟩

private theorem brFinish (R : RootData cs I) (g : brGrid R) :
    Nonempty (Barriers cs I R) := by
  obtain ⟨n,a,f,hg⟩ := g
  refine ⟨{ family := {T | brFlat R T}
            D := brD R
            overlap := fun _ h _ h' ne _ => brOverlap R h h' ne
            charts := fun _ h => brChart R h
            N := brLoss (Fin (n + 1)) a
            center := brCenter cs f a
            subset := fun _ _ _ h => brChainMem h
            mono := fun _ _ _ he _ h => brChainMono h he
            loss := fun _ h => brChainLoss R f a h
            avoid := ?_ }⟩
  intro q u v hq hw he hstr b hb c hc forc
  obtain ⟨p,s,hl,hr,hps,hpm,hpi⟩ := hb
  obtain ⟨l,w,hl',hr',hlw,hlm,hli⟩ := hc
  have hred := (R.best _ hw).1
  have hu := brLeft hred
  have hnd := R.distinct q hq
  have hbc := brForced R hq forc
  have pair := brBefPairs (steps cs q)
  have hb' := (List.pairwise_append.mp (pair.sublist hps)).2.2
  have hc' := (List.pairwise_cons.mp (List.pairwise_append.mp (pair.sublist hlw)).2.1).1
  have hp (r : W) (h : r ∈ p) := hpm _ (List.mem_append_left _ h)
  have hw' (t : W) (h : t ∈ w) := hlm _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have cross : ∀ r ∈ p, ∀ t ∈ w, meetWall cs r t := by
    intro r h₁ t h₂
    have hrt := brTrans hnd (hb' r h₁ b List.mem_cons_self) (brTrans hnd hbc (hc' t h₂))
    exact brMeet R hq hrt (fun h => (hp r h₁).2 ((brSide R hu).mpr h))
      ((brSide R hu).mp (hw' t h₂))
  obtain ⟨T,ht,hk,x,htp,htw⟩ :=
    hg q hq p s l w b c hl hr hl' hr' hps hlw hpi hli cross forc
  have hwn : w.Nodup := (List.nodup_cons.mp
    (List.nodup_append.mp (hnd.sublist hlw)).2.1).2
  have hpn : p.Nodup := (List.nodup_append.mp (hnd.sublist hps)).1
  apply hstr
  apply brStraddle R ht hw x
  · rw [← hr'] at hk; exact hk.trans (brLower R hwn x hu htw hw')
  · classical
    let F := (fun r : W => x * r * x⁻¹) '' (↑p.toFinset : Set W)
    have hf : F.ncard = a := by
      unfold F
      rw [Set.ncard_image_of_injOn (by
        intro r _ t _ hh; exact mul_left_cancel (mul_right_cancel hh : x * r = x * t)),
        Set.ncard_coe_finset,List.toFinset_card_of_nodup hpn,hl]
    apply hk.trans
    rw [← hf]
    apply Set.ncard_le_ncard _ ((brSepFinite R _ _).inter_of_left _)
    rintro _ ⟨r,hm,rfl⟩
    have h := List.mem_toFinset.mp hm
    refine ⟨?_,htp _ h⟩
    intro heq
    have ht' := (R.separation q hq x r).mp (hp _ h).1
    rw [he] at ht'
    apply ht'
    have hn := mt (R.separation u hu x r).mpr (hp _ h).2
    exact (not_not.mp hn).trans heq


private theorem brFiniteCase (R : RootData cs I) [Finite W] :
    Nonempty (Barriers cs I R) := by
  classical
  refine ⟨{ family := ∅
            D := 0
            overlap := by simp
            charts := by simp
            N := (Set.univ : Set W).ncard
            center := fun _ _ => ∅
            subset := fun _ _ => Set.empty_subset _
            mono := fun _ _ _ _ => Set.Subset.rfl
            loss := fun _ _ _ _ => Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
            avoid := by simp }⟩

private theorem brSmallCase (R : RootData cs I) (hs : brSmall R Finset.univ) :
    Nonempty (Barriers cs I R) := by
  have hcomm : brComm cs Finset.univ ∅ :=
    brCommAll (by simp)
  have hw : brWide cs Finset.univ (Finset.univ ∪ ∅) 0 := by
    intro r _ ho
    obtain ⟨u, hu, rfl, _⟩ := R.optimal r
    exact False.elim (ho ((R.restricted _ _ hu).mpr (by simp [InLetters])))
  have hch := brEncode R hs (brProveEnds R (by simp) hcomm hw)
  refine ⟨{ family := {Finset.univ}
            D := 0
            overlap := ?_
            charts := ?_
            N := 0
            center := fun _ X => X
            subset := fun _ _ => Set.Subset.rfl
            mono := fun _ => monotone_id
            loss := by simp
            avoid := ?_ }⟩
  · rintro T (rfl : T = Finset.univ) U (rfl : U = Finset.univ) h
    exact False.elim (h rfl)
  · rintro T (rfl : T = Finset.univ)
    exact hch
  · intro q u v hq hw' he hn b hb c hc _
    cases u with
    | nil => simp [crossed,steps] at hc
    | cons i u =>
      cases v with
      | nil =>
        rw [List.append_nil] at he
        apply hb.2
        apply (brSide R (R.best _ (by simpa using hw')).1).mpr
        rw [← he]
        exact (brSide R hq).mp hb.1
      | cons j v =>
        exact hn ⟨Finset.univ,rfl,[],i::u,j::v,[],rfl,(List.append_nil _).symm,
          by simp, by simp, by simp [InLetters], by simp [InLetters]⟩


private theorem brReflectionComm (R : RootData cs I) {t : W} (hr : Wall cs r) (ht : Wall cs t)
    (h : R.form (R.root t) (R.root r) = 0) : Commute r t := by
  have hc : Wall cs (r * t * r⁻¹) := by
    obtain ⟨x,i,rfl⟩ := ht
    exact ⟨r*x,i,by group⟩
  have he : R.root (r * t * r⁻¹) = R.root t := by
    have hh := R.conjugate r t ht
    rw [brWallAct R hr,h,mul_zero,zero_smul,sub_zero] at hh
    rcases hh with e | e
    · exact e.symm
    have hz : R.root t = 0 := by
      funext i
      have := congrFun e i
      have hp := (R.positive t ht).1 i
      have hp' := (R.positive _ hc).1 i
      simp only [Pi.neg_apply] at this
      change R.root t i = 0
      linarith
    have := (R.positive t ht).2
    simp [hz] at this
  have eq := brRootInj R hc ht he
  change r * t = t * r
  exact (mul_inv_eq_iff_eq_mul.mp eq)

private theorem brReverseComm (R : RootData cs I) {s : W}
    (hx : x ∈ Par cs U) (hy : y ∈ Par cs V)
    (hb : ∀ t : W, (side cs t x ↔ side cs t y) → (side cs t x ↔ side cs t z))
    (hr : Wall cs r) (hs : Wall cs s)
    (hr' : r ∉ Par cs U) (hs' : s ∉ Par cs V)
    (hzr : side cs r z) (hzs : side cs s z) : Commute r s := by
  by_cases h : R.form (R.root s) (R.root r) = 0
  · exact brReflectionComm R hr hs h
  have hnotr : ¬ ∀ i, i ∉ U → R.root r i = 0 := mt (R.rootSupport _ hr U).mpr hr'
  have hnots : ¬ ∀ i, i ∉ V → R.root s i = 0 := mt (R.rootSupport _ hs V).mpr hs'
  push Not at hnotr hnots
  obtain ⟨i,hi,hri⟩ := hnotr
  obtain ⟨j,hj,hsj⟩ := hnots
  have hry : side cs r y := by
    by_contra hn
    have hx' : ¬ side cs r x := fun h => hr' (brParSide R hx h)
    exact hx' ((hb r (iff_of_false hx' hn)).mpr hzr)
  have hsx : side cs s x := by
    by_contra hn
    have hy' : ¬ side cs s y := fun h => hs' (brParSide R hy h)
    exact hn ((hb s (iff_of_false hn hy')).mpr hzs)
  have hrj := (R.rootSupport _ hr V).mp (brParSide R hy hry) j hj
  have hsi := (R.rootSupport _ hs U).mp (brParSide R hx hsx) i hi
  let t := r * s * r⁻¹
  have ht : Wall cs t := by
    obtain ⟨p,a,hsa⟩ := hs
    exact ⟨r*p,a,by unfold t; rw [hsa]; group⟩
  let d := 2 * R.form (R.root s) (R.root r)
  have he : R.root s - d • R.root r = R.root t := by
    have h' := R.conjugate r s hs
    rw [brWallAct R hr] at h'
    rcases h' with h' | h'
    · exact h'
    have hc := congrFun h' j
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hrj,mul_zero,sub_zero,Pi.neg_apply] at hc
    have hspos := (R.positive _ hs).1 j
    have htpos := (R.positive _ ht).1 j
    change R.root s j = - R.root t j at hc
    exact False.elim (hsj (by linarith))
  have hei := congrFun he i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hsi,zero_sub] at hei
  have hej := congrFun he j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hrj,mul_zero,sub_zero] at hej
  have hdn : d ≠ 0 := mul_ne_zero (by norm_num) h
  have hd : d ≤ 0 := by
    have hp := (R.positive _ ht).1 i
    have he' : d * R.root r i ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_left he' (lt_of_le_of_ne ((R.positive _ hr).1 i) hri.symm)
  have htx : ¬ side cs t x := by
    intro h
    have hi' := (R.rootSupport _ ht U).mp (brParSide R hx h) i hi
    exact neg_ne_zero.mpr (mul_ne_zero hdn hri) (hei.trans hi')
  have hty : ¬ side cs t y := by
    intro h
    exact hsj (hej.trans ((R.rootSupport _ ht V).mp (brParSide R hy h) j hj))
  exfalso
  apply htx
  apply (hb t (iff_of_false htx hty)).mpr
  rw [R.signs _ _ ht, ← he, map_sub, map_smul]
  intro k
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact sub_nonpos.mpr (le_trans ((R.signs z s hs).mp hzs k)
    (mul_nonneg_of_nonpos_of_nonpos hd ((R.signs z r hr).mp hzr k)))

private theorem brEither (R : RootData cs I) (h : r ∈ Par cs (T ∪ brPerp R T))
    (hr : Wall cs r) : r ∈ Par cs T ∨ r ∈ Par cs (brPerp R T) := by
  by_contra! he
  have hn := mt (R.rootSupport _ hr _).mpr he.1
  have hn' := mt (R.rootSupport _ hr _).mpr he.2
  push Not at hn hn'
  obtain ⟨i,hi,hi'⟩ := hn
  obtain ⟨j,hj,hj'⟩ := hn'
  have mem (b : B) (hb : R.root r b ≠ 0) : b ∈ T ∪ brPerp R T := by
    by_contra h'
    exact hb ((R.rootSupport _ hr _).mp h b h')
  obtain ⟨a,ha,b,hb,_,hb',hab⟩ := R.connected r hr T
    ⟨j,(Finset.mem_union.mp (mem j hj')).resolve_right hj,hj'⟩ ⟨i,hi,hi'⟩
  have hbp := (Finset.mem_union.mp (mem b hb')).resolve_left hb
  exact hab ((R.symm _ _).trans (((brMemPerp R b).mp hbp).2 a ha))


private theorem brPositiveAt (R : RootData cs I) (hr : Wall cs r) (hn : ¬ side cs r x) :
    ∀ i, 0 ≤ R.act x⁻¹ (R.root r) i := by
  have hw : Wall cs (x⁻¹ * r * (x⁻¹)⁻¹) := by
    obtain ⟨p,j,rfl⟩ := hr
    exact ⟨x⁻¹ * p,j,by group⟩
  rcases R.conjugate x⁻¹ _ hr with h | h
  · rw [h]; exact (R.positive _ hw).1
  exfalso
  apply hn
  rw [R.signs _ _ hr,h]
  exact fun i => neg_nonpos.mpr ((R.positive _ hw).1 i)

private theorem brThird (R : RootData cs I) {s : W} (hr : Wall cs r) (hs : Wall cs s)
    (hr' : r ∉ Par cs U) (hs' : s ∈ Par cs U) (hn : ¬ Commute r s)
    (hxr : side cs r x) (hyr : side cs r y) (hsd : ¬ (side cs s x ↔ side cs s y)) :
    Wall cs (r * s * r⁻¹) ∧ r * s * r⁻¹ ∉ Par cs U ∧
      (side cs (r * s * r⁻¹) x ∨ side cs (r * s * r⁻¹) y) := by
  let t := r * s * r⁻¹
  have ht : Wall cs t := by
    obtain ⟨p,j,e⟩ := hs
    exact ⟨r*p,j,by unfold t; rw [e]; group⟩
  have ho := mt (R.rootSupport _ hr U).mpr hr'
  push Not at ho
  obtain ⟨i,hi,hri⟩ := ho
  have hsi := (R.rootSupport _ hs U).mp hs' i hi
  let d := 2 * R.form (R.root s) (R.root r)
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) (mt (brReflectionComm R hr hs) hn)
  have hp : 0 < R.root r i := lt_of_le_of_ne ((R.positive _ hr).1 i) hri.symm
  have htp := (R.positive _ ht).1 i
  have eq : R.root s - d • R.root r = R.root t ∨ R.root s - d • R.root r = -R.root t := by
    rw [← brWallAct R hr]
    exact R.conjugate r s hs
  change Wall cs t ∧ t ∉ Par cs U ∧ (side cs t x ∨ side cs t y)
  refine ⟨ht,?_,?_⟩
  · intro hm
    have hti := (R.rootSupport _ ht U).mp hm i hi
    rcases eq with h | h <;> have h' := congrFun h i <;>
      simp [hti,hsi,hd,hri] at h'
  · rcases eq with h | h
    · have he := congrFun h i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hsi] at he
      have hle : d ≤ 0 := nonpos_of_mul_nonpos_left (by linarith : d * R.root r i ≤ 0) hp
      have hneg (z : W) (hz : side cs r z) (hz' : side cs s z) : side cs t z := by
        rw [R.signs _ _ ht, ← h,map_sub,map_smul]
        intro j
        exact sub_nonpos.mpr (le_trans ((R.signs z s hs).mp hz' j)
          (mul_nonneg_of_nonpos_of_nonpos hle ((R.signs z r hr).mp hz j)))
      by_cases hc : side cs s x
      · exact Or.inl (hneg _ hxr hc)
      exact Or.inr (hneg _ hyr (by by_contra h'; exact hsd (iff_of_false hc h')))
    · have he := congrFun h i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hsi,Pi.neg_apply] at he
      have hge : 0 ≤ d := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ d * R.root r i) hp
      have hneg (z : W) (hz : side cs r z) (hz' : ¬ side cs s z) : side cs t z := by
        rw [R.signs _ _ ht, ← neg_eq_iff_eq_neg.mpr h, map_neg,map_sub,map_smul]
        intro j
        simp only [Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        exact neg_nonpos.mpr (sub_nonneg.mpr (le_trans
          (mul_nonpos_of_nonneg_of_nonpos hge ((R.signs z r hr).mp hz j))
          (brPositiveAt R hs hz' j)))
      by_cases hc : side cs s x
      · exact Or.inr (hneg _ hyr (fun h' => hsd (iff_of_true hc h')))
      exact Or.inl (hneg _ hxr hc)

private def brBlocked (cs : CoxeterSystem M W) (U : Finset B) (z s : W) : Prop :=
  ∀ a, (∀ t, Wall cs t → t ∉ Par cs U → side cs t z → Commute t a) → Commute s a

private theorem brNextBlock (R : RootData cs I) {s : W}
    (hr : brBlocked cs U x r) (hs : Wall cs s) (hn : ¬ Commute r s)
    (hsd : ¬ (side cs s x ↔ side cs s y))
    (inc : ∀ t, t ∉ Par cs U → side cs t x → side cs t y) : brBlocked cs U y s := by
  intro a ha
  by_cases h : s ∈ Par cs U
  · have h' : ¬ ∀ t, Wall cs t → t ∉ Par cs U → side cs t x → Commute t s :=
      fun he => hn (hr _ he)
    push Not at h'
    obtain ⟨t,ht,ho,hz,he⟩ := h'
    have hz' := inc t ho hz
    obtain ⟨hw,hw',hv⟩ := brThird R ht hs ho h he hz hz' hsd
    have hu := ha _ hw hw' (hv.elim (inc _ hw') id)
    have hc := ha _ ht ho hz'
    have hh := hc.inv_left.mul_left (hu.mul_left hc)
    rw [show t⁻¹ * (t * s * t⁻¹ * t) = s by group] at hh
    exact hh
  apply ha s hs h
  by_contra hy
  exact hsd (iff_of_false (fun hx => hy (inc _ h hx)) hy)

private theorem brThrough (R : RootData cs I) (hcomm : brComm cs T V) (hd : Disjoint T V)
    (hx : x ∈ Par cs (T ∪ brPerp R T)) (hy : y ∈ Par cs (V ∪ brPerp R V))
    (Z : Set W)
    (between : ∀ z ∈ Z, ∀ t, (side cs t x ↔ side cs t y) → (side cs t x ↔ side cs t z))
    (ordered : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ s, (side cs s z ↔ side cs s x) →
      (side cs s z' ↔ side cs s y) → s ∈ brSep cs x y →
      ∀ t, (side cs t z ↔ side cs t y) → (side cs t z' ↔ side cs t y))
    {b c : W} (hb : b ∈ Par cs T) (hc : c ∈ Par cs V) (hn : c ≠ 1)
    (hpath : Relation.TransGen (fun r s => ¬ Commute r s ∧
      Wall cs s ∧ s ∈ brSep cs x y ∧
      ∃ z ∈ Z, (side cs r z ↔ side cs r y) ∧ (side cs s z ↔ side cs s x)) b c) : False := by
  let U := T ∪ brPerp R T
  let L := V ∪ brPerp R V
  let Good (s : W) := s ∈ Par cs T ∨ (s ∈ Par cs (brPerp R V) ∧
    ∀ z ∈ Z, (side cs s z ↔ side cs s y) → brBlocked cs U z s)
  have step (r s : W) (h₁ : Good r) (h₂ : ¬ Commute r s) (h₃ : Wall cs s)
      (h₄ : s ∈ brSep cs x y) (z : W) (hz : z ∈ Z)
      (h₅ : side cs r z ↔ side cs r y) (h₆ : side cs s z ↔ side cs s x) : Good s := by
    have hv : s ∉ Par cs V := by
      intro h
      rcases h₁ with hr | hr
      · exact h₂ (hcomm _ hr _ h)
      · exact h₂ (((brOrth R V).2 _ h _ hr.1).symm)
    have hs (hh : s ∉ Par cs U) : side cs s y := by
      by_contra hn
      exact h₄ (iff_of_false (fun h => hh (brParSide R hx h)) hn)
    rcases h₁ with hr | hr
    · by_cases hu : s ∈ Par cs U
      · exact Or.inl ((brEither R hu h₃).resolve_right fun ht => h₂ ((brOrth R T).2 _ hr _ ht))
      have hl : s ∈ Par cs L := brParSide R hy (hs hu)
      exact Or.inr ⟨(brEither R hl h₃).resolve_left hv,
        fun w _ hw a ha => ha s h₃ hu (hw.mpr (hs hu))⟩
    · have hb' := hr.2 z hz h₅
      have hl : s ∈ Par cs L := by
        by_contra ho
        have hsn : ¬ side cs s y := fun h => ho (brParSide R hy h)
        have hsx : side cs s x := by
          by_contra h
          exact h₄ (iff_of_false h hsn)
        apply h₂
        apply hb' s
        intro t ht ht' htz
        exact brReverseComm R hx hy (between z hz) ht h₃ ht' ho htz (h₆.mpr hsx)
      refine Or.inr ⟨(brEither R hl h₃).resolve_left hv, ?_⟩
      intro w hw hsw
      apply brNextBlock R hb' h₃ h₂ (fun h => h₄ (h₆.symm.trans (h.trans hsw)))
      intro t ht htz
      have hty : side cs t y := by
        by_contra hn'
        have htx : ¬ side cs t x := fun h => ht (brParSide R hx h)
        exact htx ((between z hz t (iff_of_false htx hn')).mpr htz)
      exact (ordered z hz w hw s h₆ hsw h₄ t (iff_of_true htz hty)).mpr hty
  have hg : Good c := by
    clear hc hn
    induction hpath with
    | single h =>
      obtain ⟨h₁,h₂,h₃,z,h₄,h₅,h₆⟩ := h
      exact step _ _ (Or.inl hb) h₁ h₂ h₃ z h₄ h₅ h₆
    | tail _ h ih =>
      obtain ⟨h₁,h₂,h₃,z,h₄,h₅,h₆⟩ := h
      exact step _ _ ih h₁ h₂ h₃ z h₄ h₅ h₆
  rcases hg with h | h
  · exact hn (brTrivial R hd h hc)
  · exact hn (brTrivial R (brOrth R V).1 hc h.1)


private def brPrefix (cs : CoxeterSystem M W) (g : W) (q : List B) (z : W) :=
  ∃ p t, q = p ++ t ∧ z = g * cs.wordProd p

private theorem brPrefixMono (R : RootData cs I) {g : W} (hq : Reduced cs q)
    (hx : brPrefix cs g q x) (hy : brPrefix cs g q y) :
    brSep cs g x ⊆ brSep cs g y ∨ brSep cs g y ⊆ brSep cs g x := by
  have aux (p s : List B) (h : Reduced cs (p ++ s)) :
      brSep cs g (g * cs.wordProd p) ⊆ brSep cs g (g * cs.wordProd (p ++ s)) :=
    fun t ht e => ht (brBetween R h g t e)
  obtain ⟨p,s,rfl,rfl⟩ := hx
  obtain ⟨l,t,he,rfl⟩ := hy
  have hl : Reduced cs l := by rw [he] at hq; exact brLeft hq
  rcases List.append_eq_append_iff.mp he with ⟨m,h,h'⟩ | ⟨m,h,h'⟩
  · subst l
    exact Or.inl (aux _ _ hl)
  · subst p
    exact Or.inr (aux _ _ (brLeft hq))

private theorem brPrefixCut (R : RootData cs I) {a b : W} (g : W)
    (hq : Reduced cs q) (h : brBef (steps cs q) a b) :
    ∃ z, brPrefix cs g q z ∧ g * a * g⁻¹ ∈ brSep cs g z ∧ g * b * g⁻¹ ∉ brSep cs g z := by
  obtain ⟨l,s,he,hx,hy⟩ := h
  let p := q.take l.length
  let t := q.drop l.length
  have heq : q = p ++ t := (List.take_append_drop _ _).symm
  have hlen : l.length ≤ q.length := by
    have := brSteps cs q
    rw [he,List.length_append] at this; omega
  have hp : (steps cs p).length = l.length := by
    rw [brSteps]; exact (List.length_take).trans (min_eq_left hlen)
  have hl : steps cs p = l := by
    have h₁ := congrArg (List.take l.length) he
    rw [heq,brAppend,List.take_left] at h₁
    rw [← hp,List.take_left] at h₁
    exact h₁
  have hnd := R.distinct q hq
  rw [he] at hnd
  rw [heq] at hq
  refine ⟨g * cs.wordProd p, ⟨p,t,heq,rfl⟩,
    (R.separation _ (brLeft hq) g a).mp ?_, ?_⟩
  · change a ∈ steps cs p
    rwa [hl]
  · intro h
    have h' : b ∈ steps cs p := (R.separation _ (brLeft hq) g b).mpr h
    rw [hl] at h'
    exact (List.nodup_append.mp hnd).2.2 _ h' _ hy rfl

private theorem brIffMid {a b c d : Prop}
    (h : (¬ (a ↔ b)) → ¬ (a ↔ c)) (h' : (¬ (a ↔ c)) → ¬ (a ↔ d))
    (hbd : b ↔ d) : c ↔ d := by
  tauto

set_option maxHeartbeats 3000000 in
private theorem brNoPath (R : RootData cs I) (hq : Reduced cs q) {b c g : W}
    (hcomm : brComm cs T V) (hd : Disjoint T V)
    (hpx : brPrefix cs g q x) (hpy : brPrefix cs g q y)
    (hx : x ∈ Par cs (T ∪ brPerp R T)) (hy : y ∈ Par cs (V ∪ brPerp R V))
    (hb : g * b * g⁻¹ ∈ Par cs T) (hc : g * c * g⁻¹ ∈ Par cs V)
    (hb' : g * b * g⁻¹ ∉ brSep cs g x) (hc' : g * c * g⁻¹ ∈ brSep cs g y)
    (hf : Forced cs q b c) : False := by
  let K := fun r => g * r * g⁻¹
  let S := brSep cs g
  let Z := {z | brPrefix cs g q z ∧ S x ⊆ S z ∧ S z ⊆ S y}
  have inc {z w : W} (hp : brPrefix cs g q z) (hp' : brPrefix cs g q w)
      {s : W} (ha : s ∉ S z) (hb : s ∈ S w) : S z ⊆ S w :=
    (brPrefixMono R hq hp hp').resolve_right (fun h => ha (h hb))
  have bet (z : W) (hz : z ∈ Z) (t : W)
      (he : side cs t x ↔ side cs t y) : side cs t x ↔ side cs t z := by
    have h₁ := @hz.2.1 t
    have h₂ := @hz.2.2 t
    simp only [S,brSep,Set.mem_setOf_eq] at h₁ h₂
    tauto
  have ord (z : W) (hz : z ∈ Z) (w : W) (hw : w ∈ Z) (s : W)
      (h₁ : side cs s z ↔ side cs s x) (h₂ : side cs s w ↔ side cs s y)
      (h₃ : s ∈ brSep cs x y) (t : W) (h₄ : side cs t z ↔ side cs t y) :
      side cs t w ↔ side cs t y := by
    have h₅ : s ∉ S z := by
      intro h
      have h' := hz.2.2 h
      change ¬ (side cs s g ↔ side cs s z) at h
      change ¬ (side cs s g ↔ side cs s y) at h'
      exact h₃ (by tauto)
    have h₆ : s ∈ S w := by
      change ¬ (side cs s x ↔ side cs s y) at h₃
      simp only [S,brSep,Set.mem_setOf_eq] at h₅ ⊢
      tauto
    have h₇ : t ∈ S z → t ∈ S w := fun h => inc hz.1 hw.1 h₅ h₆ h
    have h₈ := @hw.2.2 t
    simp only [S,brSep,Set.mem_setOf_eq] at h₇ h₈
    exact brIffMid h₇ h₈ h₄
  let E (r s : W) := ¬ Commute r s ∧ Wall cs s ∧ s ∈ brSep cs x y ∧
    ∃ z ∈ Z, (side cs r z ↔ side cs r y) ∧ (side cs s z ↔ side cs s x)
  have edge (r s : W) (hr : K r ∉ S x) (hs : K s ∈ S y)
      (h : ¬ Commute r s ∧ ∃ p l t, steps cs q = p ++ (r :: l) ++ (s :: t)) :
      E (K r) (K s) := by
    obtain ⟨hn,p,l,t,he⟩ := h
    have hbef : brBef (steps cs q) r s := ⟨_,_,he,by simp,by simp⟩
    obtain ⟨z,hz,hzr,hzs⟩ := brPrefixCut R g hq hbef
    have h₁ := inc hpx hz hr hzr
    have h₂ := inc hz hpy hzs hs
    have h₃ := h₂ hzr
    have h₄ : K s ∉ S x := fun h => hzs (h₁ h)
    have hw : Wall cs s := brWall (cs := cs) (u := q) (by simp [crossed,he])
    obtain ⟨a,i,hai⟩ := hw
    refine ⟨?_, ⟨g*a,i,by unfold K; rw [hai]; group⟩, ?_, z, ⟨hz,h₁,h₂⟩, ?_, ?_⟩
    · intro h'
      apply hn
      change g * r * g⁻¹ * (g * s * g⁻¹) = g * s * g⁻¹ * (g * r * g⁻¹) at h'
      have h'' : g * (r * s) * g⁻¹ = g * (s * r) * g⁻¹ := by
        calc
          _ = g * r * g⁻¹ * (g * s * g⁻¹) := by group
          _ = _ := h'.trans (by group)
      exact mul_left_cancel (mul_right_cancel h'' : g * (r*s) = g * (s*r))
    · simp only [K,S,brSep,Set.mem_setOf_eq] at hs h₄ ⊢
      tauto
    · simp only [K,S,brSep,Set.mem_setOf_eq] at hzr h₃ ⊢
      tauto
    · simp only [K,S,brSep,Set.mem_setOf_eq] at hzs h₄ ⊢
      tauto
  have ep : Relation.TransGen E (K b) (K c) := by
    clear hc
    induction hf with
    | single h => exact .single (edge _ _ hb' hc' h)
    | @tail r s h h' ih =>
      obtain ⟨z,hz,hzr,hzs⟩ := brPrefixCut R g hq
        (show brBef (steps cs q) r s by
          obtain ⟨_,p,l,t,he⟩ := h'
          exact ⟨_,_,he,by simp,by simp⟩)
      obtain ⟨w,hw,hwb,hwr⟩ := brPrefixCut R g hq (brForced R hq h)
      have hu : K r ∉ S x := fun hr => hwr ((inc hpx hw hb' hwb) hr)
      have hv : K r ∈ S y := (inc hz hpy hzs hc') hzr
      exact (ih hv).tail (edge _ _ hu hc' h')
  have hcn : K c ≠ 1 := by
    intro h
    obtain ⟨p,s,he,_,hh⟩ := brForced R hq hf
    have hw : Wall cs c := brWall (cs := cs) (u := q) (by simp [crossed,he,hh])
    have hc1 : c = 1 := by
      calc
        _ = g⁻¹ * K c * g := by unfold K; group
        _ = _ := by rw [h]; group
    have h' := brNegSelf R hw
    rw [hc1,inv_one] at h'
    exact brOne cs _ h'
  exact brThrough R hcomm hd hx hy Z bet ord hb hc hcn ep

private def brLayout (R : RootData cs I) : Prop :=
  ∃ (n a : ℕ) (f : W → W → Fin (n + 1)),
    ∀ (q : List B), Reduced cs q →
    ∀ (p s l w : List W) (b c : W),
      p.length = a → s.length = a → l.length = a → w.length = a →
      (p ++ b :: s).Sublist (steps cs q) →
      (l ++ c :: w).Sublist (steps cs q) →
      (∃ i, (p ++ b :: s).Pairwise (fun r t => f r t = i)) →
      (∃ j, (l ++ c :: w).Pairwise (fun r t => f r t = j)) →
      (∀ r ∈ p, ∀ t ∈ w, meetWall cs r t) →
      (∃ T, brFlat R T ∧ brK R T ≤ a ∧ ∃ x : W,
        (∀ r ∈ p, x * r * x⁻¹ ∈ Par cs T) ∧ (∀ r ∈ w, x * r * x⁻¹ ∈ Par cs T)) ∨
      ∃ (T V : Finset B) (g x y : W), brComm cs T V ∧ Disjoint T V ∧
        brPrefix cs g q x ∧ brPrefix cs g q y ∧ x ∈ Par cs (T ∪ brPerp R T) ∧
        y ∈ Par cs (V ∪ brPerp R V) ∧ g * b * g⁻¹ ∈ Par cs T ∧ g * c * g⁻¹ ∈ Par cs V ∧
        g * b * g⁻¹ ∉ brSep cs g x ∧ g * c * g⁻¹ ∈ brSep cs g y

private theorem brAssemble (R : RootData cs I) (h : brLayout R) :
    Nonempty (Barriers cs I R) := by
  apply brFinish R
  obtain ⟨n,a,f,hf⟩ := h
  refine ⟨n,a,f,?_⟩
  intro q hq p s l w b c hp hs hl hw hps hlw h₁ h₂ hm hbc
  rcases hf q hq p s l w b c hp hs hl hw hps hlw h₁ h₂ hm with h | h
  · exact h
  obtain ⟨T,V,g,x,y,hc,hd,hpx,hpy,hx,hy,hb,hc',hb',hc''⟩ := h
  exact False.elim (brNoPath R hq hc hd hpx hpy hx hy hb hc' hb' hc'' hbc)


private def brCone (R : RootData cs I) (d : B → ℝ) : Prop :=
  (∀ i, 0 ≤ d i) ∧ ∀ i, R.form d (simpleVec i) ≤ 0

private noncomputable def brSupport (d : B → ℝ) : Finset B := by
  classical
  exact Finset.univ.filter (fun i => d i ≠ 0)

private theorem brSupportMem {d : B → ℝ} {i : B} :
    i ∈ brSupport d ↔ d i ≠ 0 := by
  classical
  simp [brSupport]

private theorem brRise (R : RootData cs I) {d : B → ℝ} (hd : brCone R d)
    {i : B} (hu : Reduced cs (i :: u)) :
    R.act (cs.wordProd u) d ≤ R.act (cs.wordProd (i :: u)) d := by
  have hn : ¬ side cs (cs.simple i) (cs.wordProd u) := by
    intro h
    have ht := (brSide R (brRight (u := [i]) hu)).mpr h
    have hnd := R.distinct _ hu
    rw [steps,List.nodup_cons] at hnd
    exact hnd.1 (List.mem_map.mpr ⟨_,ht,by group⟩)
  have hpos := brPositiveAt R (brSimpleWall cs i) hn
  rw [R.simple] at hpos
  have he : R.form (R.act (cs.wordProd u) d) (simpleVec i) =
      R.form d (R.act (cs.wordProd u)⁻¹ (simpleVec i)) := by
    rw [← R.invariant (cs.wordProd u) d, ← brAct, mul_inv_cancel, map_one]
    rfl
  have hle : R.form (R.act (cs.wordProd u) d) (simpleVec i) ≤ 0 := by
    rw [he,brExpandR R]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hpos j) (hd.2 j)
  rw [CoxeterSystem.wordProd_cons,brAct,R.action]
  intro j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have hj := (R.positive _ (brSimpleWall cs i)).1 j
  rw [R.simple] at hj
  linarith only [mul_nonpos_of_nonpos_of_nonneg hle hj]

private theorem brGrow (R : RootData cs I) {d : B → ℝ} (hd : brCone R d)
    (hu : Reduced cs u) : d ≤ R.act (cs.wordProd u) d := by
  induction u with
  | nil =>
    rw [CoxeterSystem.wordProd_nil,map_one]
    exact le_refl _
  | cons i u ih =>
    exact (ih (brRight (u := [i]) hu)).trans (brRise R hd hu)

private theorem brMono (R : RootData cs I) {d : B → ℝ} (hd : brCone R d)
    (x : W) : d ≤ R.act x d := by
  obtain ⟨u,hu,rfl,_⟩ := R.optimal x
  exact brGrow R hd hu

private theorem brGrows (R : RootData cs I) {d : B → ℝ} (hd : brCone R d)
    (x : W) : brSupport d ⊆ brSupport (R.act x d) := by
  intro i hi
  exact brSupportMem.mpr (((hd.1 i).lt_of_ne (Ne.symm (brSupportMem.mp hi))).trans_le
    (brMono R hd x i)).ne'

private theorem brFreeze (R : RootData cs I) {d : B → ℝ} (hd : brCone R d)
    {i : B} (hu : Reduced cs (i :: u)) (hz : R.act (cs.wordProd (i :: u)) d i = 0) :
    R.act (cs.wordProd (i :: u)) d = R.act (cs.wordProd u) d ∧
      i ∈ brPerp R (brSupport d) := by
  let v := R.act (cs.wordProd u) d
  have h₁ : d ≤ v := brGrow R hd (brRight (u := [i]) hu)
  have h₂ : ∀ j, 0 ≤ v j := fun j => (hd.1 j).trans (h₁ j)
  have he : v i = 0 := le_antisymm ((brRise R hd hu i).trans hz.le) (h₂ _)
  have hdi : d i = 0 := le_antisymm ((h₁ _).trans he.le) (hd.1 _)
  have hv : R.form v (simpleVec i) = 0 := by
    rw [CoxeterSystem.wordProd_cons,brAct,R.action] at hz
    change v i - (2 * R.form v (simpleVec i)) * simpleVec i i = 0 at hz
    rw [he,show simpleVec i i = 1 by simp [simpleVec]] at hz
    linarith
  constructor
  · rw [CoxeterSystem.wordProd_cons,brAct,R.action]
    change v - (2 * R.form v (simpleVec i)) • simpleVec i = v
    rw [hv,mul_zero,zero_smul,sub_zero]
  · refine (brMemPerp R i).mpr ⟨fun h => brSupportMem.mp h hdi,?_⟩
    intro j hj
    have hp : 0 < v j := ((hd.1 j).lt_of_ne (brSupportMem.mp hj).symm).trans_le (h₁ _)
    rw [R.symm]
    by_contra hn
    have neg (k : B) : v k * R.form (simpleVec k) (simpleVec i) ≤ 0 := by
      by_cases hk : k = i
      · rw [hk,he,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (h₂ _) (R.offDiag _ _ hk)
    have ne : j ≠ i := fun h => (brSupportMem.mp hj) (h.symm ▸ hdi)
    have hlt : R.form v (simpleVec i) < 0 := by
      rw [brExpand R]
      exact Finset.sum_neg' (fun k _ => neg k) ⟨j,Finset.mem_univ _,
        mul_neg_of_pos_of_neg hp ((R.offDiag _ _ ne).lt_of_ne hn)⟩
    exact hlt.ne hv

private theorem brLift (R : RootData cs I) {d : B → ℝ} (hd : brCone R d)
    (hx : brSupp T (R.act x d)) :
    ∃ y ∈ Par cs T, R.act x d = R.act y d ∧
      y⁻¹ * x ∈ Par cs (brSupport d ∪ brPerp R (brSupport d)) := by
  obtain ⟨u,hu,rfl,_⟩ := R.optimal x
  let U := brSupport d ∪ brPerp R (brSupport d)
  have lift (v : List B) (hv : Reduced cs v) (h : brSupp T (R.act (cs.wordProd v) d)) :
      ∃ y ∈ Par cs T, R.act (cs.wordProd v) d = R.act y d := by
    induction v with
    | nil => exact ⟨1,(Par cs T).one_mem,by rw [CoxeterSystem.wordProd_nil]⟩
    | cons i v ih =>
      have hv' := brRight (u := [i]) hv
      have hs : brSupp T (R.act (cs.wordProd v) d) := fun j hj =>
        le_antisymm ((brRise R hd hv j).trans (h j hj).le)
          ((hd.1 _).trans (brGrow R hd hv' _))
      obtain ⟨y,hy,he⟩ := ih hv' hs
      by_cases hi : i ∈ T
      · exact ⟨cs.simple i * y,(Par cs T).mul_mem (brSimple cs hi) hy,
          by rw [CoxeterSystem.wordProd_cons,brAct,he,brAct]⟩
      exact ⟨y,hy,(brFreeze R hd hv (h i hi)).1.trans he⟩
  have stable (v : List B) (hv : Reduced cs v) (h : R.act (cs.wordProd v) d = d) :
      cs.wordProd v ∈ Par cs U := by
    induction v with
    | nil => rw [CoxeterSystem.wordProd_nil]; exact (Par cs U).one_mem
    | cons i v ih =>
      have hv' := brRight (u := [i]) hv
      have he := le_antisymm ((brRise R hd hv).trans h.le) (brGrow R hd hv')
      have hi : i ∈ U := by
        by_cases hz : d i = 0
        · exact Finset.mem_union_right _ (brFreeze R hd hv (by rw [h,hz])).2
        exact Finset.mem_union_left _ (brSupportMem.mpr hz)
      rw [CoxeterSystem.wordProd_cons]
      exact (Par cs U).mul_mem (brSimple cs hi) (ih hv' he)
  obtain ⟨y,hy,he⟩ := lift u hu hx
  refine ⟨y,hy,he,?_⟩
  obtain ⟨v,hv,ev,_⟩ := R.optimal (y⁻¹ * cs.wordProd u)
  rw [← ev]
  exact stable v hv (by rw [ev,brAct,he,← brAct,inv_mul_cancel,map_one]; rfl)


private theorem brInvol (R : RootData cs I) (hr : Wall cs r) : r⁻¹ = r := by
  obtain ⟨g,i,rfl⟩ := hr
  simp [mul_inv_rev,CoxeterSystem.inv_simple,mul_assoc]

private theorem brPairPos (R : RootData cs I) {s : W}
    (hr : Wall cs r) (hs : Wall cs s) (hn : ¬ meetWall cs r s)
    (hxr : side cs r x) (hxs : ¬ side cs s x)
    (hyr : side cs r y) (hys : side cs s y) :
    1 ≤ R.form (R.root r) (R.root s) := by
  have hle := le_of_not_gt (mt (R.crossing _ _ hr hs).mpr hn)
  rw [le_abs] at hle
  rcases hle with h | h
  · exact h
  by_contra _
  have hi : ¬ side cs r (r * y) := by
    intro h'
    rw [R.signs _ _ hr,mul_inv_rev,brInvol R hr,brAct,brWallAct R hr,(R.positive _ hr).2,
      mul_one,two_smul,show R.root r - (R.root r + R.root r) = -R.root r by abel,
      map_neg] at h'
    have hz : R.act y⁻¹ (R.root r) = 0 := by
      funext j
      have a := h' j
      have b := (R.signs _ _ hr).mp hyr j
      change -R.act y⁻¹ (R.root r) j ≤ 0 at a
      change R.act y⁻¹ (R.root r) j = 0
      linarith
    have := R.invariant y⁻¹ (R.root r) (R.root r)
    simp [hz,(R.positive _ hr).2] at this
  have hj : side cs s (r * y) := by
    rw [R.signs _ _ hs,mul_inv_rev,brInvol R hr,brAct,brWallAct R hr,map_sub,map_smul,
      R.symm (R.root s) (R.root r)]
    intro j
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_nonpos.mpr (le_trans ((R.signs _ _ hs).mp hys j)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) ((R.signs _ _ hr).mp hyr j)))
  apply hn
  intro i j
  by_cases hi' : i
  · by_cases hj' : j
    · exact ⟨y,iff_of_true hyr hi',iff_of_true hys hj'⟩
    exact ⟨x,iff_of_true hxr hi',iff_of_false hxs hj'⟩
  by_cases hj' : j
  · exact ⟨r*y,iff_of_false hi hi',iff_of_true hj hj'⟩
  exact ⟨1,iff_of_false (brOne cs _) hi',iff_of_false (brOne cs _) hj'⟩

private theorem brStill (R : RootData cs I) (hr : Wall cs r) {i : B}
    (hne : R.root r ≠ simpleVec i) :
    ∃ s, Wall cs s ∧ R.act (cs.simple i) (R.root r) = R.root s := by
  let z := cs.simple i * r * (cs.simple i)⁻¹
  have hz : Wall cs z := by
    obtain ⟨g,j,rfl⟩ := hr
    exact ⟨cs.simple i*g,j,by unfold z; group⟩
  rcases R.conjugate (cs.simple i) r hr with h | h
  · exact ⟨z,hz,h⟩
  have he : R.root r = R.root r i • simpleVec i := by
    funext j
    by_cases hj : j = i
    · simp [hj,simpleVec]
    have ha := congrFun h j
    rw [R.action] at ha
    have hp := (R.positive _ hr).1 j
    have hp' := (R.positive _ hz).1 j
    change _ = -R.root z j at ha
    simp [simpleVec, Pi.single_apply, hj, Ne.symm hj] at ha ⊢
    linarith
  have hnorm := (R.positive _ hr).2
  conv at hnorm => lhs; rw [he]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,R.diag] at hnorm
  have hon : R.root r i = 1 := by nlinarith [(R.positive _ hr).1 i]
  exact False.elim (hne (he.trans (by rw [hon,one_smul])))

private def brRealize (R : RootData cs I) (r s a b : W) : Prop :=
  Wall cs a ∧ Wall cs b ∧ ∃ g, R.act g (R.root r) = -R.root a ∧ R.act g (R.root s) = R.root b

private theorem brMinPair (R : RootData cs I) {r s a b : W}
    (h : brRealize R r s a b) :
    ∃ a' b', brRealize R r s a' b' ∧ ∀ c d, brRealize R r s c d →
      ∑ i, (R.root a' + R.root b') i ≤ ∑ i, (R.root c + R.root d) i := by
  classical
  let H (p : W × W) := ∑ i, (R.root p.1 + R.root p.2) i
  let F := {p : W × W | brRealize R r s p.1 p.2 ∧ H p ≤ H (a,b)}
  have hf : F.Finite := by
    apply ((R.heights (H (a,b))).prod (R.heights (H (a,b)))).subset
    rintro ⟨x,y⟩ ⟨⟨hx,hy,_⟩,hxy⟩
    have h₁ : 0 ≤ ∑ i, R.root x i := Finset.sum_nonneg fun i _ => (R.positive _ hx).1 i
    have h₂ : 0 ≤ ∑ i, R.root y i := Finset.sum_nonneg fun i _ => (R.positive _ hy).1 i
    simp only [H,Pi.add_apply,Finset.sum_add_distrib] at hxy ⊢
    exact ⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩⟩
  obtain ⟨⟨u,v⟩, hu, hmin⟩ := hf.toFinset.exists_min_image H
    ⟨(a,b), hf.mem_toFinset.mpr ⟨h,le_refl _⟩⟩
  have hm := hf.mem_toFinset.mp hu
  refine ⟨u,v,hm.1,?_⟩
  intro c d hcd
  by_cases he : H (c,d) ≤ H (a,b)
  · exact hmin (c,d) (hf.mem_toFinset.mpr ⟨hcd,he⟩)
  exact hm.2.trans (le_of_not_ge he)

private theorem brMinCone (R : RootData cs I) {r s a b : W}
    (hp : 1 ≤ R.form (R.root r) (R.root s))
    (hab : brRealize R r s a b)
    (hm : ∀ c d, brRealize R r s c d →
      ∑ i, (R.root a + R.root b) i ≤ ∑ i, (R.root c + R.root d) i) :
    brCone R (R.root a + R.root b) := by
  obtain ⟨ha,hb,g,hga,hgb⟩ := hab
  have hpair := R.invariant g (R.root r) (R.root s)
  rw [hga,hgb,map_neg,LinearMap.neg_apply] at hpair
  constructor
  · exact fun j => add_nonneg ((R.positive _ ha).1 j) ((R.positive _ hb).1 j)
  intro i
  by_contra! hi
  have hne₁ : R.root a ≠ simpleVec i := by
    intro he
    rw [← he,map_add,LinearMap.add_apply,(R.positive _ ha).2,R.symm (R.root b)] at hi
    linarith
  have hne₂ : R.root b ≠ simpleVec i := by
    intro he
    rw [← he,map_add,LinearMap.add_apply,(R.positive _ hb).2] at hi
    linarith
  obtain ⟨c,hc,hec⟩ := brStill R ha hne₁
  obtain ⟨d,hd,hed⟩ := brStill R hb hne₂
  have hcd := hm c d ⟨hc,hd,cs.simple i * g,by rw [brAct,hga,map_neg,hec],
    by rw [brAct,hgb,hed]⟩
  rw [← hec,← hed,← map_add,R.action] at hcd
  let w := R.root a + R.root b
  have he : ∑ j, simpleVec i j = 1 := by simp [simpleVec,Pi.single_apply]
  have hs : ∀ z : ℝ, ∑ j, (w - z • simpleVec i) j = (∑ j, w j) - z := by
    intro z
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
      he,mul_one]
  change (∑ j, w j) ≤ ∑ j, (w - (2 * R.form w (simpleVec i)) • simpleVec i) j at hcd
  rw [hs] at hcd
  change 0 < R.form w (simpleVec i) at hi
  linarith


private def brGood (R : RootData cs I) (T : Finset B) (d : B → ℝ) : Prop :=
  brCone R d ∧ brSupport d = T ∧
    ∃ a b, Wall cs a ∧ Wall cs b ∧ d = R.root a + R.root b ∧
      R.form (R.root a) (R.root b) ≠ 0

private theorem brSuppIff {d : B → ℝ} : brSupp T d ↔ brSupport d ⊆ T := by
  constructor
  · intro h i hi
    by_contra hn
    exact brSupportMem.mp hi (h i hn)
  · intro h i hi
    by_contra hn
    exact hi (h (brSupportMem.mpr hn))

private theorem brBoth (R : RootData cs I) {a b : W} (ha : Wall cs a) (hb : Wall cs b)
    (h : brSupp T (R.root a + R.root b)) : a ∈ Par cs T ∧ b ∈ Par cs T := by
  have hh (i : B) (hi : i ∉ T) : R.root a i + R.root b i = 0 := h i hi
  rw [R.rootSupport a ha, R.rootSupport b hb]
  constructor <;> intro i hi <;> linarith [hh i hi,(R.positive _ ha).1 i,(R.positive _ hb).1 i]

private theorem brOrthForm (R : RootData cs I) {v w : B → ℝ}
    (hv : brSupp T v) (hw : brSupp (brPerp R T) w) : R.form v w = 0 := by
  rw [brExpand R]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ T
  · rw [brExpandR R]
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ brPerp R T
    · rw [R.symm,((brMemPerp R j).mp hj).2 _ hi,mul_zero]
    rw [hw j hj,zero_mul]
  rw [hv i hi,zero_mul]

private theorem brUnsplittable (R : RootData cs I) {d : B → ℝ} (hd : brGood R T d)
    (h : T ⊆ U ∪ brPerp R U) : T ⊆ U ∨ T ⊆ brPerp R U := by
  obtain ⟨_,he,a,b,ha,hb,rfl,hn⟩ := hd
  have hs := brBoth R ha hb (T := U ∪ brPerp R U) (brSuppIff.mpr (by rw [he]; exact h))
  have both (L : Finset B) (h₁ : a ∈ Par cs L) (h₂ : b ∈ Par cs L) : T ⊆ L := by
    rw [← he,← brSuppIff]
    intro i hi
    rw [Pi.add_apply,(R.rootSupport _ ha _).mp h₁ _ hi,
      (R.rootSupport _ hb _).mp h₂ _ hi,add_zero]
  rcases brEither R hs.1 ha with h₁ | h₁ <;> rcases brEither R hs.2 hb with h₂ | h₂
  · exact Or.inl (both _ h₁ h₂)
  · exact False.elim (hn (brOrthForm R ((R.rootSupport _ ha _).mp h₁)
      ((R.rootSupport _ hb _).mp h₂)))
  · exact False.elim (hn ((R.symm _ _).trans (brOrthForm R ((R.rootSupport _ hb _).mp h₂)
      ((R.rootSupport _ ha _).mp h₁))))
  · exact Or.inr (both _ h₁ h₂)

private theorem brNonempty (R : RootData cs I) {d : B → ℝ} (hd : brGood R T d) :
    T.Nonempty := by
  obtain ⟨_,he,a,b,ha,hb,rfl,hn⟩ := hd
  by_contra hem
  have hz : R.root a = 0 := by
    funext i
    have hi : i ∉ T := fun h => hem ⟨i,h⟩
    exact (R.rootSupport _ ha T).mp (brBoth R ha hb (T := T) (brSuppIff.mpr he.le)).1 i hi
  exact hn (by rw [hz,map_zero,LinearMap.zero_apply])

private theorem brVanish (R : RootData cs I) {v : B → ℝ} (hv : ∀ i, 0 ≤ v i)
    {i : B} (he : R.form v (simpleVec i) = 0) :
    i ∈ brSupport v ∪ brPerp R (brSupport v) := by
  by_cases hi : i ∈ brSupport v
  · exact Finset.mem_union_left _ hi
  refine Finset.mem_union_right _ ((brMemPerp R i).mpr ⟨hi,?_⟩)
  intro j hj
  rw [R.symm]
  by_contra hn
  have neg (k : B) : v k * R.form (simpleVec k) (simpleVec i) ≤ 0 := by
    by_cases hk : k = i
    · rw [hk,not_not.mp (mt brSupportMem.mpr hi),zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hv _) (R.offDiag _ _ hk)
  have hji : j ≠ i := by rintro rfl; contradiction
  have hlt : R.form v (simpleVec i) < 0 := by
    rw [brExpand R]
    exact Finset.sum_neg' (fun k _ => neg k) ⟨j,Finset.mem_univ _,
      mul_neg_of_pos_of_neg ((hv j).lt_of_ne (brSupportMem.mp hj).symm)
        ((R.offDiag _ _ hji).lt_of_ne hn)⟩
  exact hlt.ne he

private theorem brZeros (R : RootData cs I) {d v : B → ℝ} (hd : brCone R d)
    (hv : ∀ i, 0 ≤ v i) (h : R.form d v = 0) :
    ∀ i ∈ brSupport v, R.form d (simpleVec i) = 0 := by
  intro i hi
  by_contra hn
  have hlt : R.form d v < 0 := by
    rw [brExpandR R]
    exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hv _) (hd.2 j))
      ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg ((hv i).lt_of_ne (brSupportMem.mp hi).symm)
        ((hd.2 i).lt_of_ne hn)⟩
  exact hlt.ne h

private theorem brDich (R : RootData cs I) {d e : B → ℝ}
    (hd : brGood R T d) (he : brGood R V e) (ho : R.form d e = 0) :
    T = V ∨ V ⊆ brPerp R T := by
  have split {A C : Finset B} {v w : B → ℝ} (hv : brGood R A v) (hw : brGood R C w)
      (hz : R.form v w = 0) : C ⊆ A ∨ C ⊆ brPerp R A := by
    apply brUnsplittable R hw
    rw [← hv.2.1,← hw.2.1]
    exact fun _ hi => brVanish R hv.1.1 (brZeros R hv.1 hw.1.1 hz _ hi)
  rcases split hd he ho with h | h
  · rcases split he hd ((R.symm _ _).trans ho) with h' | h'
    · exact Or.inl (Finset.Subset.antisymm h' h)
    obtain ⟨i,hi⟩ := brNonempty R he
    exact False.elim (((brMemPerp R _).mp (h' (h hi))).1 hi)
  exact Or.inr h

private theorem brGoodFlat (R : RootData cs I) {d e : B → ℝ}
    (hd : brGood R T d) (he : brGood R T e) (ho : R.form d e = 0) : brFlat R T := by
  classical
  have hn := brNonempty R hd
  have hp (i : B) (hi : i ∈ T) : 0 < d i :=
    (hd.1.1 i).lt_of_ne (brSupportMem.mp (hd.2.1.symm ▸ hi : i ∈ brSupport d)).symm
  have hr : brRad R T d :=
    ⟨brSuppIff.mpr hd.2.1.le,by rw [← he.2.1]; exact brZeros R hd.1 he.1.1 ho⟩
  refine ⟨hn,d,hr,hp,?_⟩
  intro v hv
  obtain ⟨i,hi,hmin⟩ := T.exists_min_image (fun j => v j / d j) hn
  let a := v i / d i
  let w := v - a • d
  have hw : brRad R T w := by
    constructor
    · intro j hj
      simp [w,hv.1 _ hj,hr.1 _ hj]
    · intro j hj
      simp [w,hv.2 _ hj,hr.2 _ hj]
  have hw' (j : B) : 0 ≤ w j := by
    by_cases hj : j ∈ T
    · exact sub_nonneg.mpr ((le_div_iff₀ (hp j hj)).mp (hmin j hj))
    exact (hw.1 j hj).ge
  have hz : w i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (v i) (hp i hi).ne').symm
  have sub : T ⊆ brSupport w ∪ brPerp R (brSupport w) :=
    fun j hj => brVanish R hw' (hw.2 j hj)
  rcases brUnsplittable R hd sub with h | h
  · exact False.elim (brSupportMem.mp (h hi) hz)
  refine ⟨a,sub_eq_zero.mp (show w = 0 from ?_)⟩
  funext j
  by_cases hj : j ∈ T
  · exact not_not.mp (mt brSupportMem.mpr ((brMemPerp R _).mp (h hj)).1)
  exact hw.1 _ hj


private theorem brWallConj (cs : CoxeterSystem M W) (g : W) (hr : Wall cs r) :
    Wall cs (g * r * g⁻¹) := by
  obtain ⟨w,i,rfl⟩ := hr
  exact ⟨g*w,i,by group⟩

private theorem brConjSupp (R : RootData cs I) (g : W) (hr : Wall cs r) :
    g * r * g⁻¹ ∈ Par cs T ↔ brSupp T (R.act g (R.root r)) := by
  rw [R.rootSupport _ (brWallConj cs g hr)]
  rcases R.conjugate g r hr with h | h <;> simp [h,brSupp]

private def brNormal (R : RootData cs I) (T : Finset B) (r s : W) : Prop :=
  ∃ d g, brGood R T d ∧ R.act g (R.root s - R.root r) = d ∧ brSupp T (R.act g (R.root r))

private theorem brFind (R : RootData cs I) (hq : Reduced cs q) {s : W}
    (h : brBef (steps cs q) r s) (hn : ¬ meetWall cs r s) :
    ∃ T, brNormal R T r s := by
  obtain ⟨w,hwr,hws⟩ := brBefSide R hq h
  obtain ⟨p,l,he,hpr,hls⟩ := h
  have h₁ : r ∈ crossed cs q := by simp [crossed,he,hpr]
  have h₂ : s ∈ crossed cs q := by simp [crossed,he,hls]
  have hr := brWall h₁
  have hs := brWall h₂
  have hp := brPairPos R hr hs hn hwr hws ((brSide R hq).mp h₁) ((brSide R hq).mp h₂)
  have ha := brWallConj cs w⁻¹ hr
  have hb := brWallConj cs w⁻¹ hs
  have er : R.act w⁻¹ (R.root r) = -R.root (w⁻¹*r*(w⁻¹)⁻¹) := by
    rcases R.conjugate w⁻¹ r hr with h | h
    · have hz : R.root (w⁻¹*r*(w⁻¹)⁻¹) = 0 := by
        funext i
        have hh := (R.signs _ _ hr).mp hwr i
        rw [h] at hh
        exact le_antisymm hh ((R.positive _ ha).1 i)
      rw [h,hz,neg_zero]
    exact h
  have es : R.act w⁻¹ (R.root s) = R.root (w⁻¹*s*(w⁻¹)⁻¹) := by
    rcases R.conjugate w⁻¹ s hs with h | h
    · exact h
    exact False.elim (hws ((R.signs w s hs).mpr (by
      rw [h]; exact fun i => neg_nonpos.mpr ((R.positive _ hb).1 i))))
  obtain ⟨a,b,hab,hm⟩ := brMinPair R (r := r) (s := s) ⟨ha,hb,w⁻¹,er,es⟩
  have hd := brMinCone R hp hab hm
  obtain ⟨ha',hb',g,hga,hgb⟩ := hab
  have hpair := R.invariant g (R.root r) (R.root s)
  rw [hga,hgb,map_neg,LinearMap.neg_apply] at hpair
  let T := brSupport (R.root a + R.root b)
  refine ⟨T,_,g,⟨hd,rfl,a,b,ha',hb',rfl,by linarith⟩,?_,?_⟩
  · rw [map_sub,hga,hgb,sub_neg_eq_add,add_comm]
  · have hx := (brBoth R ha' hb' (T := T) (brSuppIff.mpr (by exact Finset.Subset.refl _))).1
    rw [hga]
    intro i hi
    rw [Pi.neg_apply,(R.rootSupport _ ha' _).mp hx i hi,neg_zero]

private noncomputable def brU (R : RootData cs I) (T : Finset B) := Par cs (T ∪ brPerp R T)

private def brLine (R : RootData cs I) (T : Finset B) (g : W) (L : List W) : Prop :=
  (∀ r ∈ L, Wall cs r ∧ g*r*g⁻¹ ∈ Par cs T) ∧
  L.Pairwise (fun r s => ∃ d h, brGood R T d ∧ R.act h (R.root s - R.root r) = d ∧
    h*g⁻¹ ∈ brU R T)

private theorem brTransport (R : RootData cs I) {d : B → ℝ} (hd : brGood R T d)
    {g h : W} (hs : brSupp U (R.act (g*h⁻¹) d)) :
    T ⊆ U ∧ ∃ y ∈ Par cs U, y⁻¹*g*h⁻¹ ∈ brU R T := by
  have sub : brSupport d ⊆ U := fun _ hi => (brSuppIff.mp hs) (brGrows R hd.1 (g*h⁻¹) hi)
  rw [hd.2.1] at sub
  obtain ⟨y,hy,_,h'⟩ := brLift R hd.1 hs
  rw [hd.2.1,← mul_assoc] at h'
  exact ⟨sub,y,hy,h'⟩

private theorem brUpper (R : RootData cs I) {s : W} (h : brNormal R T r s) (g : W) :
    R.act g (R.root r) ≤ R.act g (R.root s) := by
  obtain ⟨d,k,hd,he,_⟩ := h
  have h' : 0 ≤ R.act (g*k⁻¹) d := (show 0 ≤ d from hd.1.1).trans (brMono R hd.1 _)
  rw [← he,← brAct,inv_mul_cancel_right,map_sub,sub_nonneg] at h'
  exact h'

private theorem brOuter (R : RootData cs I) {L : List W}
    (hl : 2 ≤ L.length) (hp : L.Pairwise (brNormal R T)) :
    ∃ g : W, ∀ r ∈ L, brSupp T (R.act g (R.root r)) := by
  have split : ∃ r l s, L = r :: (l ++ [s]) := by
    cases L with
    | nil => simp at hl
    | cons r t =>
      cases t using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton l s => exact ⟨r,l,s,rfl⟩
  obtain ⟨r,l,s,rfl⟩ := split
  obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hp
  obtain ⟨d,g,hd,he,hs⟩ := h₁ s (by simp)
  have hs' : brSupp T (R.act g (R.root s)) := by
    intro i hi
    have hz : d i = 0 := brSuppIff.mpr hd.2.1.le i hi
    rw [← he,map_sub,Pi.sub_apply,hs i hi,sub_zero] at hz
    exact hz
  refine ⟨g,?_⟩
  intro t ht
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | ht | rfl
  · exact hs
  · have h₃ := brUpper R (h₁ t (List.mem_append_left _ ht)) g
    have h₄ := brUpper R ((List.pairwise_append.mp h₂).2.2 t ht s List.mem_cons_self) g
    intro i hi
    exact le_antisymm ((h₄ i).trans (hs' i hi).le) ((hs i hi).ge.trans (h₃ i))
  · exact hs'

private theorem brMakeLine (R : RootData cs I) {L : List W}
    (hw : ∀ r ∈ L, Wall cs r) (hl : 2 ≤ L.length) (hp : L.Pairwise (brNormal R T)) :
    ∃ g, brLine R T g L := by
  obtain ⟨g,hg⟩ := brOuter R hl hp
  refine ⟨g,fun r hr => ⟨hw r hr,(brConjSupp R g (hw r hr)).mpr (hg r hr)⟩,?_⟩
  have expand {M : List W} (hm : M ⊆ L) (hp' : M.Pairwise (brNormal R T)) :
      M.Pairwise (fun r s => ∃ d h, brGood R T d ∧ R.act h (R.root s - R.root r) = d ∧
        h*g⁻¹ ∈ brU R T) := by
    induction M with
    | nil => exact .nil
    | cons r m ih =>
      obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hp'
      refine List.pairwise_cons.mpr ⟨?_,ih (fun _ hi => hm (List.mem_cons_of_mem _ hi)) h₂⟩
      intro s hs
      obtain ⟨d,h,hd,he,_⟩ := h₁ s hs
      have hsub : brSupp T (R.act (g*h⁻¹) d) := by
        rw [← he,← brAct,inv_mul_cancel_right,map_sub]
        intro i hi
        rw [Pi.sub_apply,hg _ (hm (List.mem_cons_of_mem _ hs)) i hi,
          hg _ (hm List.mem_cons_self) i hi,sub_zero]
      obtain ⟨_,y,hy,hy'⟩ := brTransport R hd hsub
      have hyu : y ∈ brU R T := brParMono cs Finset.subset_union_left hy
      have h' := (brU R T).inv_mem ((brU R T).mul_mem hyu hy')
      rw [show (y * (y⁻¹ * g * h⁻¹))⁻¹ = h * g⁻¹ by group] at h'
      exact ⟨d,h,hd,he,h'⟩
  exact expand (fun _ hi => hi) hp


private theorem brRelocate (R : RootData cs I) {L : List W} {g k : W}
    (h : brLine R T g L) (hk : k*g⁻¹ ∈ brU R T) : brLine R T k L := by
  constructor
  · intro r hr
    obtain ⟨hw,hp⟩ := h.1 r hr
    obtain ⟨a,ha,b,hb,he,_⟩ := brSplit R (brOrth R T).2 hk
    refine ⟨hw,?_⟩
    have hc := (brOrth R T).2 _ hp _ hb
    have he' : k = a * b * g := by rw [← he]; group
    have heq : k*r*k⁻¹ = a*(b*(g*r*g⁻¹)*b⁻¹)*a⁻¹ := by rw [he']; group
    rw [heq,hc.symm.eq,mul_inv_cancel_right]
    exact (Par cs T).mul_mem ((Par cs T).mul_mem ha hp) ((Par cs T).inv_mem ha)
  · apply h.2.imp
    rintro r s ⟨d,p,hd,he,hp⟩
    refine ⟨d,p,hd,he,?_⟩
    have hm := (brU R T).mul_mem hp ((brU R T).inv_mem hk)
    rw [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right] at hm
    exact hm

private theorem brNormalColor (R : RootData cs I) :
    ∃ (n : ℕ) (f : W → W → Fin (n + 1)),
      ∀ (q : List B), Reduced cs q → ∀ (p s : List W) (b : W),
        Fintype.card B < p.length →
        (p ++ b :: s).Sublist (steps cs q) →
        (∃ i, (p ++ b :: s).Pairwise (fun r t => f r t = i)) →
        ∃ T g, brLine R T g (p ++ b :: s) := by
  classical
  letI : Fintype (brAngles R) := R.angles.fintype
  let A := (↥(brAngles R)) ⊕ Finset B
  letI : Fintype A := by unfold A; infer_instance
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let c (r t : W) : A :=
    if hz : R.form (R.root r) (R.root t) ∈ brAngles R then Sum.inl ⟨_,hz⟩
    else if h : ∃ T, brNormal R T r t then Sum.inr h.choose else Sum.inr ∅
  let f (r t : W) := (e (c r t)).castSucc
  refine ⟨_,f,?_⟩
  rintro q hq p s b hp hsub ⟨i,hi⟩
  let L := p ++ b :: s
  have hw (r : W) (hr : r ∈ L) : Wall cs r := brWall (cs := cs) (u := q) (hsub.subset hr)
  have hn := (R.distinct q hq).sublist hsub
  have ex : ∃ j : A, L.Pairwise (fun r t => c r t = j) := by
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil p (show p ≠ [] by rintro rfl; simp at hp)
    have hri := (List.pairwise_append.mp hi).2.2 r hr b List.mem_cons_self
    refine ⟨c r b,hi.imp ?_⟩
    intro u v huv
    apply e.injective
    exact Fin.ext (congrArg (fun j : Fin (Fintype.card A + 1) => j.val) (huv.trans hri.symm))
  obtain ⟨j,hj⟩ := ex
  cases j with
  | inr T =>
    have bef := (brBefPairs (steps cs q)).sublist hsub
    refine ⟨T,brMakeLine R hw (by rw [List.length_append,List.length_cons]; omega) ?_⟩
    have combine {m : List W} (h₁ : m.Pairwise (brBef (steps cs q)))
        (h₂ : m.Pairwise (fun r t => c r t = Sum.inr T)) : m.Pairwise (brNormal R T) := by
      induction m with
      | nil => exact .nil
      | cons r m ih =>
        obtain ⟨hb,hb'⟩ := List.pairwise_cons.mp h₁
        obtain ⟨hc,hc'⟩ := List.pairwise_cons.mp h₂
        refine List.pairwise_cons.mpr ⟨?_,ih hb' hc'⟩
        intro t ht
        have hrt := hc t ht
        obtain ⟨l,k,he,hr',ht'⟩ := hb t ht
        have hrw : Wall cs r := brWall (cs := cs) (u := q) (by simp [crossed,he,hr'])
        have htw : Wall cs t := brWall (cs := cs) (u := q) (by simp [crossed,he,ht'])
        have hz : R.form (R.root r) (R.root t) ∉ brAngles R := by
          intro h
          simp [c,h] at hrt
        have hmeet : ¬ meetWall cs r t := fun h =>
          hz ⟨(R.crossing _ _ hrw htw).mp h,r,t,hrw,htw,rfl⟩
        have hex := brFind R hq (hb t ht) hmeet
        simp only [c,dif_neg hz,dif_pos hex] at hrt
        have heT : hex.choose = T := Sum.inr.inj hrt
        rw [← heT]
        exact hex.choose_spec
    exact combine bef hj
  | inl z =>
    exfalso
    have eq : L.Pairwise (fun r t => R.form (R.root r) (R.root t) = z.val) := by
      apply hj.imp
      intro r t h
      by_cases hz : R.form (R.root r) (R.root t) ∈ brAngles R
      · simp only [c,dif_pos hz] at h
        exact congrArg (fun u : ↥(brAngles R) => u.val) (Sum.inl.inj h)
      simp only [c,dif_neg hz] at h
      split at h <;> contradiction
    have sym {m : List W}
        (hh : m.Pairwise (fun r t => R.form (R.root r) (R.root t) = z.val))
        (r : W) (hr : r ∈ m) (t : W) (ht : t ∈ m) (h : r ≠ t) :
        R.form (R.root r) (R.root t) = z.val := by
      induction m with
      | nil => simp at hr
      | cons a m ih =>
        obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hh
        rcases List.mem_cons.mp hr with hr₀ | hr'
        · rcases List.mem_cons.mp ht with ht₀ | ht'
          · exact False.elim (h (hr₀.trans ht₀.symm))
          · rw [hr₀]; exact h₁ t ht'
        rcases List.mem_cons.mp ht with ht₀ | ht'
        · rw [ht₀,R.symm]; exact h₁ r hr'
        exact ih h₂ hr' ht'
    let F := p.toFinset
    have mem (i : F) : i.val ∈ p := List.mem_toFinset.mp i.property
    have mem' (i : F) : i.val ∈ L := List.mem_append_left _ (mem i)
    have ne (i : F) : i.val ≠ b :=
      (List.nodup_append.mp hn).2.2 _ (mem i) _ List.mem_cons_self
    have hb : b ∈ L := List.mem_append_right _ List.mem_cons_self
    have li : LinearIndependent ℝ (fun i : F => R.root i.val) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have hz : z.val ≠ 1 := ne_of_lt ((le_abs_self z.val).trans_lt z.property.1)
      have he := congrArg (R.form (R.root i.val - R.root b)) ha
      rw [map_sum,map_zero,Finset.sum_eq_single i] at he
      · rw [map_smul,smul_eq_mul,map_sub,LinearMap.sub_apply,(R.positive _ (hw _ (mem' i))).2,
          sym eq b hb _ (mem' i) (ne i).symm] at he
        exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hz.symm)
      · intro j _ hji
        have hne : i.val ≠ j.val := fun heq => hji (Subtype.ext heq.symm)
        rw [map_smul,smul_eq_mul,map_sub,LinearMap.sub_apply,
          sym eq _ (mem' i) _ (mem' j) hne,sym eq b hb _ (mem' j) (ne j).symm,sub_self,mul_zero]
      · simp
    have bound := li.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe] at bound
    unfold F at bound
    rw [List.toFinset_card_of_nodup (List.nodup_append.mp hn).1] at bound
    exact hp.not_ge bound


private noncomputable def brH (R : RootData cs I) :=
  Nat.card (↥(brVals R) × ↥(brVals R))

private theorem brTwin (R : RootData cs I) {L p : List W} {g : W}
    (hl : brLine R T g L) (hp : p.Sublist L) (hn : brH R < p.length)
    (v w : B → ℝ) (hv : ∀ r ∈ p, R.form (R.root r) v ∈ brVals R)
    (hw : ∀ r ∈ p, R.form (R.root r) w ∈ brVals R) :
    ∃ d h, brGood R T d ∧ h*g⁻¹ ∈ brU R T ∧
      R.form d (R.act h v) = 0 ∧ R.form d (R.act h w) = 0 := by
  classical
  letI : Fintype (brVals R) := (brValsFin R).fintype
  let f : W → (↥(brVals R) × ↥(brVals R)) := fun r =>
    if h : r ∈ p then (⟨_,hv r h⟩,⟨_,hw r h⟩) else (⟨0,Or.inl rfl⟩,⟨0,Or.inl rfl⟩)
  obtain ⟨i,hi⟩ := brPigeon f p 1 (by rw [mul_one,← Nat.card_eq_fintype_card]; exact hn)
  let l := p.filter (fun x => f x = i)
  have hs : l.Sublist p := List.filter_sublist
  have hpair := hl.2.sublist (hs.trans hp)
  have hh (r : W) (hr : r ∈ l) :
      R.form (R.root r) v = i.1.val ∧ R.form (R.root r) w = i.2.val := by
    have he : f r = i := by simpa using (List.mem_filter.mp hr).2
    rw [← he]
    simp only [f,dif_pos (hs.subset hr),and_self]
  have split (m : List W) (hm : 1 < m.length) : ∃ r s k, m = r :: s :: k := by
    cases m with
    | nil => simp at hm
    | cons r k =>
      cases k with
      | nil => simp at hm
      | cons s t => exact ⟨r,s,t,rfl⟩
  obtain ⟨r,s,k,he⟩ := split l hi
  rw [he] at hpair
  obtain ⟨d,h,hd,heq,hg⟩ := (List.pairwise_cons.mp hpair).1 s List.mem_cons_self
  have hr := hh r (by simp [he])
  have ht := hh s (by simp [he])
  refine ⟨d,h,hd,hg,?_,?_⟩
  · rw [← heq,R.invariant,map_sub,LinearMap.sub_apply,hr.1,ht.1,sub_self]
  · rw [← heq,R.invariant,map_sub,LinearMap.sub_apply,hr.2,ht.2,sub_self]

private theorem brMeetVal (R : RootData cs I) {t : W} (hr : Wall cs r) (ht : Wall cs t)
    (hm : meetWall cs r t) : R.form (R.root r) (R.root t) ∈ brVals R :=
  Or.inr (Or.inr (Or.inr ⟨(R.crossing _ _ hr ht).mp hm,r,t,hr,ht,rfl⟩))

private theorem brTouch (R : RootData cs I) {L p : List W} {g t : W}
    (hl : brLine R T g L) (hp : p.Sublist L) (hn : brH R < p.length)
    (ht : Wall cs t) (hm : ∀ r ∈ p, meetWall cs t (g*r*g⁻¹)) : t ∈ brU R T := by
  let u := g⁻¹*t*(g⁻¹)⁻¹
  have hu : Wall cs u := brWallConj cs g⁻¹ ht
  have hu' : R.act g (R.root u) = R.root t ∨ R.act g (R.root u) = -R.root t := by
    have h := R.conjugate g u hu
    rwa [show g*u*g⁻¹ = t by unfold u; group] at h
  have hvals (r : W) (hr : r ∈ p) : R.form (R.root r) (R.root u) ∈ brVals R := by
    have hr' := (hl.1 _ (hp.subset hr)).1
    have hw := brWallConj cs g hr'
    apply brMeetVal R hr' hu
    apply (R.crossing _ _ hr' hu).mpr
    have hh := (R.crossing _ _ ht hw).mp (hm _ hr)
    rw [R.symm] at hh
    rw [← R.invariant g]
    rcases R.conjugate g _ hr' with h | h <;> rcases hu' with e | e <;>
      simpa only [h,e,map_neg,LinearMap.neg_apply,abs_neg] using hh
  obtain ⟨d,h,hd,hg,he,_⟩ := brTwin R hl hp hn _ _ hvals hvals
  have h' : R.form d (R.act (h*g⁻¹) (R.root t)) = 0 := by
    have inv : R.act (h*g⁻¹) (R.act g (R.root u)) = R.act h (R.root u) := by
      rw [← brAct,inv_mul_cancel_right]
    rw [← inv] at he
    rcases hu' with e | e
    · rwa [e] at he
    rwa [e,map_neg,map_neg,neg_eq_zero] at he
  have hs : h*g⁻¹*t*(h*g⁻¹)⁻¹ ∈ brU R T := by
    have hw := brWallConj cs (h*g⁻¹) ht
    have hz : R.form d (R.root (h*g⁻¹*t*(h*g⁻¹)⁻¹)) = 0 := by
      rcases R.conjugate (h*g⁻¹) _ ht with e | e
      · rwa [e] at h'
      rwa [e,map_neg,neg_eq_zero] at h'
    apply (R.rootSupport _ hw _).mpr
    intro i hi
    by_contra hn'
    apply hi
    rw [← hd.2.1]
    exact brVanish R hd.1.1 (brZeros R hd.1 (R.positive _ hw).1 hz _ (brSupportMem.mpr hn'))
  have ht' := (brU R T).mul_mem ((brU R T).mul_mem ((brU R T).inv_mem hg) hs) hg
  rw [show (h*g⁻¹)⁻¹ * (h*g⁻¹*t*(h*g⁻¹)⁻¹) * (h*g⁻¹) = t by group] at ht'
  exact ht'


private theorem brSplitSub {A : Type} {a b l : List A} (h : (a ++ b).Sublist l) :
    ∃ s t, l = s ++ t ∧ a.Sublist s ∧ b.Sublist t := by
  induction l generalizing a with
  | nil =>
    have he := List.sublist_nil.mp h
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨[],[],rfl,List.nil_sublist _,List.nil_sublist _⟩
  | cons x l ih =>
    cases a with
    | nil => exact ⟨[],x::l,rfl,List.nil_sublist _,h⟩
    | cons y a =>
      change (y :: (a ++ b)).Sublist (x :: l) at h
      cases h with
      | cons _ hh =>
        obtain ⟨s,t,rfl,hs,ht⟩ := ih (a := y :: a) hh
        exact ⟨x::s,t,rfl,hs.cons _,ht⟩
      | cons_cons _ hh =>
        obtain ⟨s,t,rfl,hs,ht⟩ := ih (a := a) hh
        exact ⟨_::s,t,rfl,hs.cons_cons _,ht⟩

private theorem brBoundary (R : RootData cs I) (g : W) (hq : Reduced cs q)
    {a b : List W} (h : (a ++ b).Sublist (steps cs q)) :
    ∃ z, brPrefix cs g q z ∧ (∀ r ∈ a, g*r*g⁻¹ ∈ brSep cs g z) ∧
      ∀ r ∈ b, g*r*g⁻¹ ∉ brSep cs g z := by
  obtain ⟨l,s,he,ha,hb⟩ := brSplitSub h
  let p := q.take l.length
  let t := q.drop l.length
  have heq : q = p ++ t := (List.take_append_drop _ _).symm
  have hlen : l.length ≤ q.length := by
    have := brSteps cs q
    rw [he,List.length_append] at this
    omega
  have hp : (steps cs p).length = l.length := by
    rw [brSteps]; exact (List.length_take).trans (min_eq_left hlen)
  have hl : steps cs p = l := by
    have h₁ := congrArg (List.take l.length) he
    rw [heq,brAppend,List.take_left] at h₁
    rw [← hp,List.take_left] at h₁
    exact h₁
  have hnd := R.distinct q hq
  rw [he] at hnd
  rw [heq] at hq
  refine ⟨g * cs.wordProd p, ⟨p,t,heq,rfl⟩, ?_, ?_⟩
  · intro r hr
    apply (R.separation _ (brLeft hq) g r).mp
    change r ∈ steps cs p
    rw [hl]; exact ha.subset hr
  · intro r hr h'
    have hy : r ∈ steps cs p := (R.separation _ (brLeft hq) g r).mpr h'
    rw [hl] at hy
    exact (List.nodup_append.mp hnd).2.2 _ hy _ (hb.subset hr) rfl

private theorem brNear (R : RootData cs I) {p s : List W} {b g : W}
    (hq : Reduced cs q) (hsub : (p ++ b :: s).Sublist (steps cs q))
    (hl : brLine R T g (p ++ b :: s)) (hp : brH R < p.length) (hs : brH R < s.length)
    (hz : brPrefix cs g q z) (h₁ : ∀ r ∈ p, g*r*g⁻¹ ∈ brSep cs g z)
    (h₂ : ∀ r ∈ s, g*r*g⁻¹ ∉ brSep cs g z) : z ∈ brU R T := by
  by_contra hn
  obtain ⟨t,ht,ho,hz'⟩ := brOutside R (T := T ∪ brPerp R T) hn
  have cross (a : W) (ha : side cs t a) (r : W) (hr : r ∈ p ++ b :: s)
      (hr' : g*r*g⁻¹ ∈ brSep cs a z) : meetWall cs t (g*r*g⁻¹) := by
    obtain ⟨hw,hm⟩ := hl.1 _ hr
    have hw' := brWallConj cs g hw
    refine brOpposite ha hz' (brOne cs t) ?_ hr' (brNegSelf R hw')
    exact fun h => ho (brParSide R (brParMono cs Finset.subset_union_left
      ((Par cs T).inv_mem hm)) h)
  by_cases hg : side cs t g
  · exact ho (brTouch R hl (List.sublist_append_left _ _) hp ht
      (fun r hr => cross g hg _ (List.mem_append_left _ hr) (h₁ _ hr)))
  have ha : side cs t (g * cs.wordProd q) := by
    by_contra h
    obtain ⟨u,v,rfl,rfl⟩ := hz
    exact hg ((brBetween R hq g t (iff_of_false hg h)).mpr hz')
  have sub : s.Sublist (p ++ b :: s) :=
    (List.Sublist.refl s).cons b |>.trans (List.sublist_append_right _ _)
  apply ho
  apply brTouch R hl sub hs ht
  intro r hr
  apply cross _ ha r (sub.subset hr)
  have h₃ := (R.separation q hq g r).mp (hsub.subset (sub.subset hr))
  have h₄ := h₂ r hr
  simp only [brSep,Set.mem_setOf_eq] at h₄ ⊢
  tauto


private theorem brAlign (R : RootData cs I) {A C p w : List W} {g k : W}
    (h₁ : brLine R T g A) (h₂ : brLine R V k C)
    (hp : p.Sublist A) (hw : w.Sublist C)
    (np : brH R < p.length) (nw : 2 ≤ w.length)
    (hm : ∀ r ∈ p, ∀ t ∈ w, meetWall cs r t) :
    ∃ x, brLine R T x A ∧ brLine R V x C ∧
      ((T = V ∧ brFlat R T) ∨ V ⊆ brPerp R T) := by
  obtain ⟨t,u,l,rfl⟩ : ∃ t u l, w = t :: u :: l := by
    cases w with
    | nil => simp at nw
    | cons t a =>
      cases a with
      | nil => simp at nw
      | cons u l => exact ⟨t,u,l,rfl⟩
  have hv (s : W) (hs : s ∈ t :: u :: l) (r : W) (hr : r ∈ p) :
      R.form (R.root r) (R.root s) ∈ brVals R :=
    brMeetVal R (h₁.1 _ (hp.subset hr)).1 (h₂.1 _ (hw.subset hs)).1 (hm _ hr _ hs)
  obtain ⟨d,h,hd,hg,ht,hu⟩ := brTwin R h₁ hp np _ _ (hv t (by simp)) (hv u (by simp))
  obtain ⟨e,m,he,heq,hk⟩ := (List.pairwise_cons.mp (h₂.2.sublist hw)).1 u List.mem_cons_self
  let v := R.act (h*m⁻¹) e
  have hz : R.form d v = 0 := by
    unfold v
    rw [← heq,← brAct,inv_mul_cancel_right,map_sub,map_sub,ht,hu,sub_zero]
  have hle : e ≤ v := brMono R he.1 _
  have hzero := brZeros R hd.1 (fun i => (he.1.1 i).trans (hle i)) hz
  have hs : brSupp (T ∪ brPerp R T) v := by
    rw [brSuppIff,← hd.2.1]
    exact fun i hi => brVanish R hd.1.1 (hzero i hi)
  have ho : R.form d e = 0 := by
    rw [brExpandR R]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : e i = 0
    · rw [hi,zero_mul]
    rw [hzero i (brSupportMem.mpr (((he.1.1 i).lt_of_ne (Ne.symm hi)).trans_le (hle i)).ne'),mul_zero]
  obtain ⟨_,y,hy,hym⟩ := brTransport R (g := h) (h := m) he hs
  have h₁' := brRelocate R h₁ hg
  have h₂' := brRelocate R h₂ hk
  have h₁'' : y⁻¹*h*h⁻¹ ∈ brU R T := by rw [mul_inv_cancel_right]; exact (brU R T).inv_mem hy
  refine ⟨y⁻¹*h,brRelocate R h₁' h₁'',brRelocate R h₂' hym,?_⟩
  rcases brDich R hd he ho with h | h
  · subst V; exact Or.inl ⟨rfl,brGoodFlat R hd he ho⟩
  exact Or.inr h

private theorem brProveLayout (R : RootData cs I) : brLayout R := by
  classical
  obtain ⟨n,f,hf⟩ := brNormalColor R
  let a := Fintype.card B + brH R + Finset.univ.sup (brK R) + 2
  have hcard : Fintype.card B < a := by unfold a; omega
  have hh : brH R < a := by unfold a; omega
  refine ⟨n,a,f,?_⟩
  intro q hq p s l w b c hp hs hl hw hps hlw h₁ h₂ hm
  obtain ⟨T,g,hg⟩ := hf q hq p s b (by omega) hps h₁
  obtain ⟨V,k,hk⟩ := hf q hq l w c (by omega) hlw h₂
  have subp : p.Sublist (p ++ b :: s) := List.sublist_append_left _ _
  have subw : w.Sublist (l ++ c :: w) :=
    (List.Sublist.refl w).cons c |>.trans (List.sublist_append_right _ _)
  obtain ⟨z,hz,hz',hc⟩ := brAlign R hg hk subp subw (by omega) (by rw [hw]; unfold a; omega) hm
  rcases hc with ⟨he,ht⟩ | hcomm
  · subst V
    left
    have hub := Finset.le_sup (f := brK R) (Finset.mem_univ T)
    exact ⟨T,ht,by unfold a; omega,z,fun _ h => (hz.1 _ (subp.subset h)).2,
      fun _ h => (hz'.1 _ (subw.subset h)).2⟩
  right
  obtain ⟨x,hx,hxp,hxs⟩ := brBoundary R z hq hps
  have hx' := brNear R hq hps hz (by omega) (by omega) hx hxp
    (fun _ h => hxs _ (List.mem_cons_of_mem _ h))
  have hsub : ((l ++ [c]) ++ w).Sublist (steps cs q) := by
    rw [List.append_assoc]; exact hlw
  obtain ⟨y,hy,hyl,hyw⟩ := brBoundary R z hq hsub
  have hy' := brNear R hq hlw hz' (by omega) (by omega) hy
    (fun _ h => hyl _ (List.mem_append_left _ h)) hyw
  have hc : brComm cs T V := fun i hi j hj => (brOrth R T).2 i hi j (brParMono cs hcomm hj)
  exact ⟨T,V,z,x,y,hc,Disjoint.mono_right hcomm (brOrth R T).1,hx,hy,hx',hy',
    (hz.1 b (by simp)).2,(hz'.1 c (by simp)).2,hxs b List.mem_cons_self,hyl c (by simp)⟩


end BarrierProof

theorem chain_barriers (cs : CoxeterSystem M W) (I : Finset B) (R : RootData cs I) :
    Nonempty (Barriers cs I R) := by
  exact brAssemble R (brProveLayout R)

def LocalWords (cs : CoxeterSystem M W) (I : Finset B) (L : Set (List B)) : Prop :=
  RegularWords L ∧ Set.InjOn cs.wordProd L ∧
    ∀ u ∈ L, u.length = 1 ∨ ∃ T, Nonempty (Chart cs I T) ∧ InLetters T u

structure Parsing (cs : CoxeterSystem M W) (I : Finset B) where
  P : Parser (List B)
  localWords : ∀ q r, LocalWords cs I (P.edge q r)
  reps : Represents P cs.wordProd
  J : Type
  finite : Finite J
  d : J → W
  e : J
  base : d e = 1
  visit : ∀ ts, P.reads P.start ts →
    Route (mI cs I) d e (ts.map cs.wordProd) e (mI cs I (Value cs.wordProd ts))

/- A token starts exactly at the unstraddled cuts. Interior checks the
   cuts before all letters of a tail, keeping both outside contexts. -/
section TokenCuts
variable {α : Type} (F : Set (Finset α)) (D : ℕ)

private def Interior (x : List α) : List α → List α → Prop
  | [], _ => True
  | b :: u, y => Straddled F D x (b :: (u ++ y)) ∧
      Interior (x ++ [b]) u y

private def Within (x : List α) : List α → List α → Prop
  | [], _ => False
  | b :: u, y => Interior F D (x ++ [b]) u y

private def Pieces (x : List α) : List (List α) → Prop
  | [] => True
  | t :: ts => Within F D x t ts.flatten ∧
      ¬ Straddled F D (x ++ t) ts.flatten ∧ Pieces (x ++ t) ts

private theorem left_end (y : List α) : ¬ Straddled F D [] y := by
  rintro ⟨_, _, x, l, _, _, hx, _, hl, _⟩
  have := congrArg List.length hx
  simp only [List.length_nil, List.length_append] at this
  omega

private theorem right_end (x : List α) : ¬ Straddled F D x [] := by
  rintro ⟨_, _, _, _, r, y, _, hy, _, hr, _⟩
  have := congrArg List.length hy
  simp only [List.length_nil, List.length_append] at this
  omega

private theorem pieces_one (x : List α) (b : α) (ts : List (List α)) :
    Pieces F D x ([b] :: ts) ↔
      ¬ Straddled F D (x ++ [b]) ts.flatten ∧ Pieces F D (x ++ [b]) ts := by
  simp only [Pieces, Within, Interior, true_and]

private theorem pieces_more (x : List α) (b c : α) (u : List α) (ts : List (List α)) :
    Pieces F D x ((b :: c :: u) :: ts) ↔
      Straddled F D (x ++ [b]) ((c :: u) ++ ts.flatten) ∧
      Pieces F D (x ++ [b]) ((c :: u) :: ts) := by
  simp only [Pieces, Within, Interior, List.append_assoc, List.cons_append, List.nil_append,
    and_assoc]

private theorem pieces_unique (w x : List α) :
    ∃! ts : List (List α), ts.flatten = w ∧ Pieces F D x ts := by
  induction w generalizing x with
  | nil =>
    refine ⟨[], ⟨rfl, trivial⟩, ?_⟩
    rintro (_ | ⟨_ | ⟨b, t⟩, ts⟩) ⟨he, hp⟩
    · rfl
    · exact False.elim hp.1
    · simp at he
  | cons b u ih =>
    obtain ⟨ts, ⟨he, hp⟩, hun⟩ := ih (x ++ [b])
    subst u
    by_cases hs : Straddled F D (x ++ [b]) ts.flatten
    · match ts with
      | [] => exact False.elim (right_end F D _ hs)
      | [] :: _ => exact False.elim hp.1
      | (c :: v) :: vs =>
        refine ⟨(b :: c :: v) :: vs, ⟨by simp, (pieces_more F D ..).2 ⟨hs, hp⟩⟩, ?_⟩
        rintro (_ | ⟨_ | ⟨d, _ | ⟨a, z⟩⟩, zs⟩) ⟨eq, h⟩
        · simp at eq
        · exact False.elim h.1
        · simp only [List.flatten_cons, List.cons_append, List.nil_append,
            List.cons.injEq] at eq
          obtain ⟨rfl, eq⟩ := eq
          exact False.elim ((pieces_one F D .. |>.mp h).1 (eq.symm ▸ hs))
        · simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at eq
          obtain ⟨rfl, eq⟩ := eq
          have hz := hun ((a :: z) :: zs) ⟨by simpa using eq, ((pieces_more F D ..).mp h).2⟩
          cases hz
          rfl
    · refine ⟨[b] :: ts, ⟨by simp, (pieces_one F D ..).2 ⟨hs, hp⟩⟩, ?_⟩
      rintro (_ | ⟨_ | ⟨d, _ | ⟨a, z⟩⟩, zs⟩) ⟨eq, h⟩
      · simp at eq
      · exact False.elim h.1
      · simp only [List.flatten_cons, List.cons_append, List.nil_append,
          List.cons.injEq] at eq
        obtain ⟨rfl, eq⟩ := eq
        rw [hun zs ⟨eq, ((pieces_one F D ..).mp h).2⟩]
      · simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at eq
        obtain ⟨rfl, eq⟩ := eq
        apply False.elim
        apply hs
        rw [← eq]
        exact ((pieces_more F D ..).mp h).1

end TokenCuts

/- A finite description of each side of a cut. Runs test prefixes,
   so the left window reads the reversed prefix. -/
section Windows
variable {α : Type}

private def Run (T : Finset α) : ℕ → List α → Prop
  | 0, _ => True
  | _ + 1, [] => False
  | n + 1, b :: u => b ∈ T ∧ Run T n u

private theorem run_iff (T : Finset α) (n : ℕ) (u : List α) :
    Run T n u ↔ ∃ p z, u = p ++ z ∧ n ≤ p.length ∧ InLetters T p := by
  induction n generalizing u with
  | zero =>
    exact ⟨fun _ => ⟨[], u, rfl, Nat.zero_le _, by simp [InLetters]⟩, fun _ => trivial⟩
  | succ n ih =>
    constructor
    · cases u with
      | nil => exact False.elim
      | cons b u =>
        rintro ⟨hb, h⟩
        obtain ⟨p, z, rfl, hl, hp⟩ := (ih u).mp h
        refine ⟨b :: p, z, rfl, Nat.succ_le_succ hl, ?_⟩
        simpa [InLetters] using And.intro hb hp
    · rintro ⟨_ | ⟨b, p⟩, z, rfl, hl, hp⟩
      · simp at hl
      · simp only [InLetters, List.mem_cons, forall_eq_or_imp] at hp
        exact ⟨hp.1, (ih _).mpr ⟨p, z, rfl, Nat.le_of_succ_le_succ hl, hp.2⟩⟩

private theorem run_less {T : Finset α} {n : ℕ} {u : List α}
    (h : Run T (n + 1) u) : Run T n u := by
  obtain ⟨p, z, e, l, a⟩ := (run_iff ..).mp h
  exact (run_iff ..).mpr ⟨p, z, e, Nat.le_of_succ_le l, a⟩

private theorem run_take {T : Finset α} {n : ℕ} {u : List α} (h : Run T n u) :
    n ≤ u.length ∧ InLetters T (u.take n) := by
  induction n generalizing u with
  | zero => simp [InLetters]
  | succ n ih =>
    cases u with
    | nil => exact False.elim h
    | cons b u =>
      obtain ⟨hl, ht⟩ := ih h.2
      refine ⟨Nat.succ_le_succ hl, ?_⟩
      simpa [InLetters] using And.intro h.1 ht

private theorem straddle_run (F : Set (Finset α)) (D : ℕ) (x y : List α) :
    Straddled F D x y ↔ ∃ T ∈ F, Run T (D+1) x.reverse ∧ Run T (D+1) y := by
  simp only [run_iff]
  constructor
  · rintro ⟨T, ht, a, l, r, z, rfl, rfl, hl, hr, h, k⟩
    exact ⟨T, ht, ⟨l.reverse, a.reverse, List.reverse_append, by simpa using hl,
      by simpa [InLetters] using h⟩, ⟨r, z, rfl, hr, k⟩⟩
  · rintro ⟨T, ht, ⟨l, a, e, hl, h⟩, r, z, rfl, hr, k⟩
    refine ⟨T, ht, a.reverse, l.reverse, r, z, ?_, rfl, ?_, hr, ?_, k⟩
    · simpa using congrArg List.reverse e
    · simpa using hl
    · simpa [InLetters] using h

private abbrev Window (α : Type) (D : ℕ) := Finset α → Fin (D + 2) → Prop

private def window (D : ℕ) (u : List α) : Window α D :=
  fun T i => Run T i.val u

private def pushWin {D : ℕ} (b : α) (s : Window α D) : Window α D :=
  fun T i => if i.val = 0 then True else
    b ∈ T ∧ s T ⟨i.val - 1, by have := i.isLt; omega⟩

private theorem push_window (D : ℕ) (b : α) (u : List α) :
    pushWin b (window D u) = window D (b :: u) := by
  funext T i
  rcases i with ⟨_ | n, hi⟩ <;> simp [pushWin, window, Run]

private def hit (F : Set (Finset α)) {D : ℕ} (s t : Window α D) :=
  ∃ T ∈ F, s T ⟨D+1, Nat.lt_succ_self _⟩ ∧ t T ⟨D+1, Nat.lt_succ_self _⟩

private abbrev TestState (α : Type) (D : ℕ) := Window α D × Set (Window α D)

variable (F : Set (Finset α)) (D : ℕ)

private def scanLetter (p : Bool × TestState α D) (b : α) : Bool × TestState α D :=
  (false, pushWin b p.2.1, {v | pushWin b v ∈ p.2.2 ∧ (hit F p.2.1 (pushWin b v) ↔ p.1 = false)})

private theorem scan_fold (x t y : List α) (s : Set (Window α D)) (f : Bool) :
    let q := t.foldl (scanLetter F D) (f, window D x.reverse, s)
    q.2.1 = window D (x ++ t).reverse ∧
    (window D y ∈ q.2.2 ↔ window D (t ++ y) ∈ s ∧
      (if f then t = [] ∨ (¬ Straddled F D x (t ++ y) ∧ Within F D x t y)
       else Interior F D x t y)) := by
  induction t generalizing x s f with
  | nil => cases f <;> simp [Interior]
  | cons b t ih =>
    let s' : Set (Window α D) :=
      {v | pushWin b v ∈ s ∧ (hit F (window D x.reverse) (pushWin b v) ↔ f = false)}
    let q := t.foldl (scanLetter F D) (false, window D (x ++ [b]).reverse, s')
    have h : (b :: t).foldl (scanLetter F D) (f, window D x.reverse, s) = q := by
      simp [List.foldl_cons, scanLetter, push_window, q, s']
    dsimp only
    rw [h]
    obtain ⟨ha, hb⟩ := ih (x ++ [b]) s' false
    constructor
    · simpa [q] using ha
    · have hv : window D y ∈ q.2.2 ↔ window D (t ++ y) ∈ s' ∧
          Interior F D (x ++ [b]) t y := hb
      rw [hv]
      have hh : hit F (window D x.reverse) (window D (b :: (t ++ y))) ↔
          Straddled F D x (b :: (t ++ y)) := (straddle_run ..).symm
      cases f <;> simp [s', push_window, hh, Interior, Within, and_assoc]

end Windows

section TokenShape
variable {cs : CoxeterSystem M W} {I : Finset B} {R : RootData cs I}
    (H : Barriers cs I R)

private theorem equal_support {T U : Finset B} (ht : T ∈ H.family) (hu : U ∈ H.family)
    {x y : List B} (h : x ++ y ∈ R.words)
    (htx : Run T (H.D + 1) x.reverse) (hux : Run U (H.D + 1) x.reverse) :
    T = U := by
  by_contra hn
  let l := (x.reverse.take (H.D + 1)).reverse
  let z := (x.reverse.drop (H.D + 1)).reverse
  have hx : z ++ l = x := by
    dsimp only [z, l]
    rw [← List.reverse_append, List.take_append_drop, List.reverse_reverse]
  have hl : l ∈ R.words := R.factors z l y (by rw [hx]; exact h)
  obtain ⟨hb, ht'⟩ := run_take htx
  have le := H.overlap T ht U hu hn l (R.best _ hl).1
    (by simpa [l, InLetters] using ht') (by simpa [l, InLetters] using (run_take hux).2)
  simp only [l, List.length_reverse, List.length_take] at le
  simp only [List.length_reverse] at hb
  omega

private theorem interior_letters {x t y : List B} (h : x ++ t ++ y ∈ R.words)
    (hi : Interior H.family H.D x t y) {T : Finset B} (ht : T ∈ H.family)
    (hl : Run T (H.D + 1) x.reverse) : InLetters T t := by
  induction t generalizing x with
  | nil => simp [InLetters]
  | cons b t ih =>
    obtain ⟨hs, hi'⟩ := (show Straddled H.family H.D x (b :: (t ++ y)) ∧
      Interior H.family H.D (x ++ [b]) t y from hi)
    obtain ⟨U, hu, hux, huy⟩ := (straddle_run ..).mp hs
    have e := equal_support H ht hu (y := b :: (t ++ y))
      (by simpa using h) hl hux
    subst U
    have hb : b ∈ T := huy.1
    have hl' : Run T (H.D + 1) (x ++ [b]).reverse := by
      rw [List.reverse_append]
      exact ⟨hb, run_less hl⟩
    have ht' := ih (x := x ++ [b]) (by simpa using h) hi' hl'
    simpa [InLetters] using And.intro hb ht'

private def Allowed {α : Type} (L : Set (List α)) (F : Set (Finset α)) (u : List α) :=
  u ∈ L ∧ u ≠ [] ∧ (u.length = 1 ∨ ∃ T ∈ F, InLetters T u)

private theorem token_allowed {x t y : List B} (h : x ++ t ++ y ∈ R.words)
    (hi : Within H.family H.D x t y) : Allowed R.words H.family t := by
  refine ⟨R.factors _ _ _ h, ?_, ?_⟩
  · rintro rfl
    exact hi
  match t with
  | [] => exact False.elim hi
  | [b] => exact Or.inl rfl
  | b :: c :: t =>
    have h' : (x ++ [b]) ++ (c :: t) ++ y ∈ R.words := by simpa using h
    have hi' : Interior H.family H.D (x ++ [b]) (c :: t) y := hi
    have hs : Straddled H.family H.D (x ++ [b]) (c :: (t ++ y)) := hi'.1
    obtain ⟨T, ht, hl, _⟩ := (straddle_run ..).mp hs
    have hb : b ∈ T := by
      rw [List.reverse_append] at hl
      exact hl.1
    refine Or.inr ⟨T, ht, ?_⟩
    simpa [InLetters] using And.intro hb (interior_letters H h' hi' ht hl)

end TokenShape

/- The parser keeps a forward state for the reference language, a
   left window, and the set of right windows still allowed. Reading
   a letter pulls the latter set back by pushWin and tests this cut. -/
section TokenMachine
variable {α : Type}

private theorem regular_fold {Q : Type} [Finite Q] {L : Set (List α)}
    (step : Q → α → Q) (s : Q) (ok : Q → Prop)
    (spec : ∀ u, u ∈ L ↔ ok (u.foldl step s)) : RegularWords L := by
  classical
  let _ := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let go := fun i a => e (step (e.symm i) a)
  refine ⟨_, go, e s, {i | ok (e.symm i)}, ?_⟩
  have fold (u : List α) (q : Q) : u.foldl go (e q) = e (u.foldl step q) := by
    induction u generalizing q with
    | nil => rfl
    | cons b u ih =>
      simp only [List.foldl_cons]
      rw [show go (e q) b = e (step q b) by simp [go], ih]
  intro u
  rw [spec, fold]
  simp

private abbrev Shape (α : Type) := Fin 3 × Set α

private def shape (t : List α) : Shape α :=
  (⟨min 2 t.length, by omega⟩, {b | b ∈ t})

private def shapeStep (s : Shape α) (b : α) : Shape α :=
  (⟨min 2 (s.1.val + 1), by omega⟩, insert b s.2)

private theorem shape_append (t : List α) (b : α) :
    shapeStep (shape t) b = shape (t ++ [b]) := by
  apply Prod.ext
  · apply Fin.ext
    simp only [shape, shapeStep, List.length_append, List.length_cons, List.length_nil]
    omega
  · ext a
    simp [shape, shapeStep, or_comm]

private def shapeOK (F : Set (Finset α)) (s : Shape α) : Prop :=
  s.1.val ≠ 0 ∧ (s.1.val = 1 ∨ ∃ T ∈ F, ∀ b ∈ s.2, b ∈ T)

private theorem shape_spec (L : Set (List α)) (F : Set (Finset α)) (u : List α) :
    Allowed L F u ↔ u ∈ L ∧ shapeOK F (shape u) := by
  have h0 : min 2 u.length ≠ 0 ↔ u ≠ [] := by
    change (¬ min 2 u.length = 0) ↔ (¬ u = [])
    rw [← List.length_eq_zero_iff]
    omega
  have h1 : min 2 u.length = 1 ↔ u.length = 1 := by omega
  simp only [Allowed, shapeOK, shape, h0, h1, Set.mem_ofPred_eq, InLetters]

private theorem reads_ite {X : Type} (P : Parser X) (q r : P.Q) (t : X) (ts : List X)
    (h : Prop) [Decidable h] (he : P.step q t = if h then some r else none) :
    P.reads q (t :: ts) ↔ h ∧ P.reads r ts := by
  change (∃ p, P.step q t = some p ∧ P.reads p ts) ↔ _
  by_cases hh : h
  · rw [if_pos hh] at he
    constructor
    · rintro ⟨p, hp, htail⟩
      have hpr : p = r := Option.some.inj (hp.symm.trans he)
      subst p
      exact ⟨hh, htail⟩
    · exact fun h' => ⟨r, he, h'.2⟩
  · rw [if_neg hh] at he
    constructor
    · rintro ⟨p, hp, _⟩
      rw [he] at hp
      contradiction
    · exact fun h' => (hh h'.1).elim

private abbrev ParseQ (α : Type) (D n : ℕ) := Fin n × TestState α D

variable [Fintype α] {n : ℕ} (L : Set (List α)) (F : Set (Finset α)) (D : ℕ)
    (δ : Fin n → α → Fin n) (s : Fin n) (A : Set (Fin n))

private noncomputable def cutParser : Parser (List α) := by
  classical
  exact { Q := ParseQ α D n
          finite := by infer_instance
          start := (s, window D [], Set.univ)
          step := fun q t => if Allowed L F t then
            some (t.foldl δ q.1, (t.foldl (scanLetter F D) (true, q.2)).2) else none
          accept := {q | q.1 ∈ A ∧ window D [] ∈ q.2.2} }

private theorem regular_edge (ha : ∀ u, u ∈ L ↔ u.foldl δ s ∈ A)
    (q r : ParseQ α D n) : RegularWords ((cutParser L F D δ s A).edge q r) := by
  classical
  let Z := Fin n × Fin n × (Bool × TestState α D) × Shape α
  let go : Z → α → Z := fun z b =>
    (δ z.1 b, δ z.2.1 b, scanLetter F D z.2.2.1 b, shapeStep z.2.2.2 b)
  let z₀ : Z := (s, q.1, (true, q.2), shape [])
  let ok : Z → Prop := fun z =>
    (z.1 ∈ A ∧ shapeOK F z.2.2.2) ∧ (z.2.1, z.2.2.1.2) = r
  apply regular_fold go z₀ ok
  have hf (u : List α) : u.foldl go z₀ =
      (u.foldl δ s, u.foldl δ q.1, u.foldl (scanLetter F D) (true, q.2), shape u) := by
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton t b ih =>
      simp only [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, go, shape_append]
  intro u
  rw [hf]
  change (if Allowed L F u then some (u.foldl δ q.1,
    (u.foldl (scanLetter F D) (true, q.2)).2) else none) = some r ↔ _
  by_cases hu : Allowed L F u
  · rw [if_pos hu]
    simp only [ok, ← ha, ← shape_spec, hu, true_and, Option.some.injEq]
  · rw [if_neg hu]
    simp only [ok, ← ha, ← shape_spec, hu, false_and, reduceCtorEq]

end TokenMachine

section MachineCorrect
variable {cs : CoxeterSystem M W} {I : Finset B} {R : RootData cs I}
    (H : Barriers cs I R) {n : ℕ} (δ : Fin n → B → Fin n) (s : Fin n) (A : Set (Fin n))

private theorem parser_local (ha : ∀ u, u ∈ R.words ↔ u.foldl δ s ∈ A)
    (q r : ParseQ B H.D n) :
    LocalWords cs I ((cutParser R.words H.family H.D δ s A).edge q r) := by
  classical
  have allowed (t) (ht : t ∈ (cutParser R.words H.family H.D δ s A).edge q r) :
      Allowed R.words H.family t := by
    by_contra h
    simp [Parser.edge, cutParser, h] at ht
  refine ⟨regular_edge _ _ _ _ _ _ ha q r, ?_, ?_⟩
  · intro t ht u hu he
    exact (R.unique _).unique ⟨(allowed t ht).1, he⟩ ⟨(allowed u hu).1, rfl⟩
  · intro t ht
    rcases (allowed t ht).2.2 with h | ⟨T, hT, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨T, H.charts _ hT, hl⟩

private theorem parser_reads (ha : ∀ u, u ∈ R.words ↔ u.foldl δ s ∈ A)
    (x : List B) (S : Set (Window B H.D)) (ts : List (List B)) :
    (cutParser R.words H.family H.D δ s A).reads
      (x.foldl δ s, window H.D x.reverse, S) ts ↔
    x ++ ts.flatten ∈ R.words ∧ window H.D ts.flatten ∈ S ∧
      ¬ Straddled H.family H.D x ts.flatten ∧ Pieces H.family H.D x ts := by
  classical
  induction ts generalizing x S with
  | nil =>
    change (x.foldl δ s ∈ A ∧ window H.D [] ∈ S) ↔ _
    simp [ha, right_end, Pieces]
  | cons t ts ih =>
    let q := t.foldl (scanLetter H.family H.D) (true, window H.D x.reverse, S)
    have he := reads_ite (cutParser R.words H.family H.D δ s A)
      (x.foldl δ s, window H.D x.reverse, S) (t.foldl δ (x.foldl δ s), q.2)
      t ts (Allowed R.words H.family t) rfl
    have hf := scan_fold H.family H.D x t ts.flatten S true
    have hl : q.2.1 = window H.D (x ++ t).reverse := hf.1
    have hr : window H.D ts.flatten ∈ q.2.2 ↔
        window H.D (t ++ ts.flatten) ∈ S ∧
        (t = [] ∨ (¬ Straddled H.family H.D x (t ++ ts.flatten) ∧
          Within H.family H.D x t ts.flatten)) := hf.2
    rw [he, List.flatten_cons, Pieces, ← List.foldl_append,
      show q.2 = (window H.D (x ++ t).reverse, q.2.2) from Prod.ext hl rfl,
      ih (x ++ t) q.2.2, hr]
    constructor
    · rintro ⟨ht, hw, ⟨hs, h0 | hi⟩, hn, hp⟩
      · exact (ht.2.1 h0).elim
      · exact ⟨by simpa only [List.append_assoc] using hw, hs, hi.1, hi.2, hn, hp⟩
    · rintro ⟨hw, hs, h1, hi, hn, hp⟩
      have hw' : (x ++ t) ++ ts.flatten ∈ R.words := by
        simpa only [List.append_assoc] using hw
      exact ⟨token_allowed H hw' hi, hw', ⟨hs, Or.inr ⟨h1, hi⟩⟩, hn, hp⟩

private theorem parser_spec (ha : ∀ u, u ∈ R.words ↔ u.foldl δ s ∈ A)
    (ts : List (List B)) :
    let P := cutParser R.words H.family H.D δ s A
    P.reads P.start ts ↔ ts.flatten ∈ R.words ∧ Pieces H.family H.D [] ts := by
  have h := parser_reads H δ s A ha [] Set.univ ts
  constructor
  · intro ht
    obtain ⟨hw, _, _, hp⟩ := h.mp ht
    exact ⟨hw, hp⟩
  · rintro ⟨hw, hp⟩
    exact h.mpr ⟨hw, Set.mem_univ _, left_end _ _ _, hp⟩

omit [Fintype B] [DecidableEq B] in
private theorem value_flat (ts : List (List B)) :
    Value cs.wordProd ts = cs.wordProd ts.flatten := by
  induction ts with
  | nil => simp [Value, CoxeterSystem.wordProd_nil]
  | cons t ts ih =>
    change (ts.map cs.wordProd).prod = _ at ih
    simp only [Value, List.map_cons, List.prod_cons, ih, List.flatten_cons,
      CoxeterSystem.wordProd_append]

private theorem parser_reps (ha : ∀ u, u ∈ R.words ↔ u.foldl δ s ∈ A) :
    Represents (cutParser R.words H.family H.D δ s A) cs.wordProd := by
  intro w
  obtain ⟨u, ⟨hu, he⟩, hun⟩ := R.unique w
  obtain ⟨ts, ⟨ht, hp⟩, htu⟩ := pieces_unique H.family H.D u []
  refine ⟨ts, ⟨(parser_spec H δ s A ha ts).mpr ⟨ht.symm ▸ hu, hp⟩,
    by rw [value_flat, ht, he]⟩, ?_⟩
  rintro vs ⟨hv, hw⟩
  obtain ⟨hv', hv''⟩ := (parser_spec H δ s A ha vs).mp hv
  rw [value_flat] at hw
  exact htu vs ⟨hun _ ⟨hv', hw⟩, hv''⟩

end MachineCorrect

/- Moving selected steps to the front. The list track x u consists of
   the absolute walls of the gallery that starts at x and spells u. -/
section WallLists
variable (cs : CoxeterSystem M W)

private noncomputable def track (x : W) : List B → List W
  | [] => []
  | b :: u => (x * cs.simple b * x⁻¹) :: track (x * cs.simple b) u

omit [Fintype B] [DecidableEq B] in
private theorem track_map (x : W) (u : List B) :
    track cs x u = (steps cs u).map (fun r => x * r * x⁻¹) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih =>
    rw [track, steps, List.map_cons, List.map_map, ih]
    congr 2
    funext r
    simp only [Function.comp_apply, mul_inv_rev, mul_assoc]

omit [Fintype B] [DecidableEq B] in
private theorem track_one (u : List B) : track cs 1 u = steps cs u := by
  simp [track_map]

omit [Fintype B] [DecidableEq B] in
private theorem track_append (x : W) (u v : List B) :
    track cs x (u ++ v) = track cs x u ++ track cs (x * cs.wordProd u) v := by
  induction u generalizing x with
  | nil => simp [track, CoxeterSystem.wordProd_nil]
  | cons b u ih =>
    simp only [List.cons_append, track, ih, CoxeterSystem.wordProd_cons, mul_assoc]

omit [Fintype B] [DecidableEq B] in
private theorem steps_prefix (u v : List B) :
    crossed cs u ⊆ crossed cs (u ++ v) := by
  intro r hr
  change r ∈ steps cs (u ++ v)
  rw [← track_one, track_append, track_one]
  exact List.mem_append_left _ hr

omit [Fintype B] [DecidableEq B] in
private theorem steps_length (u : List B) : (steps cs u).length = u.length := by
  induction u <;> simp [steps, *]

omit [Fintype B] [DecidableEq B] in
private theorem track_value (x : W) (u : List B) :
    (track cs x u).reverse.prod * x = x * cs.wordProd u := by
  induction u generalizing x with
  | nil => simp [track, CoxeterSystem.wordProd_nil]
  | cons b u ih =>
    simp only [track, List.reverse_cons, List.prod_append, List.prod_singleton,
      CoxeterSystem.wordProd_cons]
    rw [mul_assoc, inv_mul_cancel_right, ih, mul_assoc]

omit [Fintype B] [DecidableEq B] in
private theorem steps_value (u : List B) :
    (steps cs u).reverse.prod = cs.wordProd u := by
  simpa only [track_one, one_mul, mul_one] using track_value cs 1 u

omit [Fintype B] [DecidableEq B] in
private theorem track_commuting (a : List B) (x y r s : W) (hx : y = x * s)
    (hr : y = r * x) (hc : ∀ w ∈ track cs y a, Commute r w) :
    track cs x a = track cs y a ∧ y * cs.wordProd a = x * cs.wordProd a * s := by
  induction a generalizing x y with
  | nil => simp [track, CoxeterSystem.wordProd_nil, hx]
  | cons b a ih =>
    rw [track] at hc
    have he : y * cs.simple b * y⁻¹ = x * cs.simple b * x⁻¹ := by
      apply mul_left_cancel (a := r)
      rw [(hc _ List.mem_cons_self).eq, hr]
      group
    have hk : y * cs.simple b = x * cs.simple b * s := by
      calc
        _ = (y * cs.simple b * y⁻¹) * y := by group
        _ = _ := by rw [he, hx]; group
    have h := ih (x * cs.simple b) (y * cs.simple b) hk
      (by rw [hr, mul_assoc]) (fun w hw => hc _ (List.mem_cons_of_mem _ hw))
    simp only [track, he, h.1, CoxeterSystem.wordProd_cons, ← mul_assoc, h.2, and_self]

private def Closed {G : Type} [Group G] (S : Set G) (l : List G) :=
  l.Pairwise (fun b c => b ∉ S → c ∈ S → Commute b c)

private noncomputable def keep {G : Type} (S : Set G) (l : List G) : List G := by
  classical
  exact l.filter (fun r => r ∈ S)

private theorem keep_keep {G : Type} {S T : Set G} (h : S ⊆ T) (l : List G) :
    keep S (keep T l) = keep S l := by
  classical
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b ∈ S
    · simp [keep, hb, h hb] at ih ⊢
      exact ih
    · by_cases ht : b ∈ T <;> simp [keep, hb, ht] at ih ⊢ <;> exact ih

private def paid {α : Type} [DecidableEq α] (I : Finset α) (u : List α) :=
  (u.filter (fun b => b ∈ I)).length

omit [Fintype B] in
private theorem paid_append (I : Finset B) (a b : List B) :
    paid I (a ++ b) = paid I a + paid I b := by
  simp [paid]

omit [Fintype B] in
private theorem paid_cons (I : Finset B) (b : B) (u : List B) :
    paid I (b :: u) = paid I [b] + paid I u :=
  paid_append I [b] u

omit [Fintype B] in
private theorem split_closed (I : Finset B) (S : Set W) (q : List B) (x : W)
    (h : Closed S (track cs x q)) :
    ∃ a b, track cs x a = keep S (track cs x q) ∧
      cs.wordProd a * cs.wordProd b = cs.wordProd q ∧
      a.length + b.length = q.length ∧ paid I a + paid I b = paid I q := by
  classical
  induction q generalizing x with
  | nil => exact ⟨[], [], rfl, by simp [CoxeterSystem.wordProd_nil], rfl, rfl⟩
  | cons t q ih =>
    rw [track, Closed, List.pairwise_cons] at h
    obtain ⟨a, b, ha, he, hl, hp⟩ := ih (x * cs.simple t) h.2
    by_cases ht : x * cs.simple t * x⁻¹ ∈ S
    · refine ⟨t :: a, b, ?_, ?_, ?_, ?_⟩
      · simp [track, ha, keep, ht]
      · rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, mul_assoc, he]
      · simp only [List.length_cons]; omega
      · rw [paid_cons, paid_cons I t q]; omega
    · have hc : ∀ w ∈ track cs (x * cs.simple t) a, Commute (x * cs.simple t * x⁻¹) w := by
        rw [ha, keep]
        intro w hw
        obtain ⟨hw', hw''⟩ := List.mem_filter.mp hw
        exact h.1 w hw' ht (of_decide_eq_true hw'')
      obtain ⟨hw, hv⟩ := track_commuting cs a x (x * cs.simple t)
        (x * cs.simple t * x⁻¹) (cs.simple t) rfl (by group) hc
      have hs : cs.simple t * cs.wordProd a = cs.wordProd a * cs.simple t := by
        rw [mul_assoc, mul_assoc x (cs.wordProd a)] at hv
        exact mul_left_cancel hv
      refine ⟨a, t :: b, ?_, ?_, ?_, ?_⟩
      · rw [hw, ha]
        simp [track, keep, ht]
      · rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, ← mul_assoc, ← hs,
          mul_assoc, he]
      · simp only [List.length_cons]; omega
      · rw [paid_cons, paid_cons I t q]; omega

end WallLists

section Ideals
variable {cs : CoxeterSystem M W} {I : Finset B} {R : RootData cs I}

omit [Fintype B] in
private theorem cost_mul (I : Finset B) (x y : W) :
    mI cs I (x * y) ≤ mI cs I x + mI cs I y := by
  obtain ⟨a, ha, hpa⟩ := min_word cs I x
  obtain ⟨b, hb, hpb⟩ := min_word cs I y
  simpa only [CoxeterSystem.wordProd_append, ha, hb, List.filter_append, List.length_append,
    hpa, hpb] using cost_on_word cs I (a ++ b)

omit [Fintype B] in
private theorem cost_one (cs : CoxeterSystem M W) (I : Finset B) : mI cs I 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using cost_on_word cs I []

omit [Fintype B] in
private theorem split_best {q : List B} (hq : Reduced cs q)
    (hop : paid I q = mI cs I (cs.wordProd q)) {S : Set W}
    (h : Closed S (steps cs q)) :
    ∃ a, Reduced cs a ∧ steps cs a = keep S (steps cs q) ∧
      paid I a = mI cs I (cs.wordProd a) ∧
      mI cs I (cs.wordProd a) + mI cs I ((cs.wordProd a)⁻¹ * cs.wordProd q) =
        mI cs I (cs.wordProd q) := by
  obtain ⟨a, b, ha, he, hl, hp⟩ := split_closed cs I S q 1 (by rw [track_one]; exact h)
  rw [track_one, track_one] at ha
  have ha' : mI cs I (cs.wordProd a) ≤ paid I a := cost_on_word _ _ _
  have hb' : mI cs I (cs.wordProd b) ≤ paid I b := cost_on_word _ _ _
  have hm := cost_mul (cs := cs) I (cs.wordProd a) (cs.wordProd b)
  rw [he] at hm
  refine ⟨a, ?_, ha, by omega, ?_⟩
  · intro v hv
    have := hq (v ++ b) (by rw [CoxeterSystem.wordProd_append, hv, he])
    rw [List.length_append] at this
    omega
  · rw [← he, inv_mul_cancel_left, he]
    omega

private noncomputable def Site (cs : CoxeterSystem M W) (q : List B) (S : Set W) :=
  (keep S (steps cs q)).reverse.prod

omit [Fintype B] in
private theorem nested_best {q : List B} (hq : Reduced cs q)
    (hop : paid I q = mI cs I (cs.wordProd q)) {S T : Set W}
    (hs : Closed S (steps cs q)) (ht : Closed T (steps cs q)) (hst : S ⊆ T) :
    mI cs I (Site cs q S) + mI cs I ((Site cs q S)⁻¹ * Site cs q T) =
      mI cs I (Site cs q T) := by
  classical
  obtain ⟨a, ra, ha, ca, _⟩ := split_best hq hop ht
  have hs' : Closed S (steps cs a) := by
    rw [ha, keep]
    exact List.Pairwise.sublist (List.filter_sublist ..) hs
  obtain ⟨b, _, hb, _, hb'⟩ := split_best ra ca hs'
  rw [ha, keep_keep hst] at hb
  unfold Site
  rw [← hb, ← ha, steps_value, steps_value]
  exact hb'

omit [Fintype B] [DecidableEq B] in
private theorem closed_of_order {S : Set W} {q : List B}
    (h : ∀ b c, Forced cs q b c → c ∈ S → b ∈ S) :
    Closed S (steps cs q) := by
  suffices ∀ l : List W, ∀ x, steps cs q = x ++ l → Closed S l from
    this _ [] rfl
  intro l
  induction l with
  | nil => exact fun _ _ => .nil
  | cons b l ih =>
    intro x hx
    rw [Closed, List.pairwise_cons]
    constructor
    · intro c hc hb hc'
      by_contra hn
      obtain ⟨y, z, rfl⟩ := List.mem_iff_append.mp hc
      apply hb
      apply h b c _ hc'
      exact Relation.TransGen.single ⟨hn, x, y, z, by simpa using hx⟩
    · exact ih (x ++ [b]) (by simpa using hx)

variable (H : Barriers cs I R)

private def ideal (q : List B) (X : Set W) : Set W :=
  {b | b ∈ H.center q X ∨ ∃ c ∈ H.center q X, Forced cs q b c}

private theorem ideal_closed (q : List B) (X : Set W) :
    Closed (ideal H q X) (steps cs q) := by
  apply closed_of_order
  intro b c h hc
  rcases hc with hc | ⟨d, hd, hcd⟩
  · exact Or.inr ⟨c, hc, h⟩
  · exact Or.inr ⟨d, hd, h.trans hcd⟩

private theorem ideal_mono (q : List B) {X Y : Set W} (h : X ⊆ Y) :
    ideal H q X ⊆ ideal H q Y := by
  rintro b (hb | ⟨c, hc, he⟩)
  · exact Or.inl (H.mono q h hb)
  · exact Or.inr ⟨c, H.mono q h hc, he⟩

private theorem ideal_disjoint {q x y : List B} (hq : Reduced cs q)
    (hw : x ++ y ∈ R.words) (he : cs.wordProd q = cs.wordProd (x ++ y))
    (hn : ¬ Straddled H.family H.D x y) :
    ∀ b ∈ H.center q (crossed cs q \ crossed cs x), b ∉ ideal H q (crossed cs x) := by
  intro b hb hi
  rcases hi with hi | ⟨c, hc, hbc⟩
  · exact (H.subset _ _ hb).2 (H.subset _ _ hi)
  · exact H.avoid _ _ _ hq hw he hn b hb c hc hbc

end Ideals

section Nearby
variable {cs : CoxeterSystem M W} {I : Finset B} (R : RootData cs I)

omit [Fintype B] [DecidableEq B] in
private theorem crossed_finite (cs : CoxeterSystem M W) (u : List B) :
    (crossed cs u).Finite := by
  classical
  exact (steps cs u).toFinset.finite_toSet.subset fun _ h => List.mem_toFinset.mpr h

include R in
private theorem crossed_count (u : List B) (hu : Reduced cs u) :
    (crossed cs u).ncard = u.length := by
  classical
  have h : crossed cs u = (↑(steps cs u).toFinset : Set W) := by
    ext b
    simp [crossed]
  rw [h, Set.ncard_coe_finset, List.toFinset_card_of_nodup (R.distinct u hu), steps_length]

include R in
private theorem crossed_side {u : List B} (hu : Reduced cs u) (r : W) :
    r ∈ crossed cs u ↔ ¬ (side cs r 1 ↔ side cs r (cs.wordProd u)) := by
  simpa only [one_mul, inv_one, mul_one] using R.separation u hu 1 r

include R in
private theorem same_crossed {u v : List B} (hu : Reduced cs u) (hv : Reduced cs v)
    (h : cs.wordProd u = cs.wordProd v) : crossed cs u = crossed cs v := by
  ext r
  rw [crossed_side R hu, crossed_side R hv, h]

include R in
private theorem dist_bound {x a : List B} (hx : Reduced cs x) (ha : Reduced cs a)
    {E : Set W} (hE : E.Finite)
    (he : ∀ r, (r ∈ crossed cs x ∧ r ∉ crossed cs a) ∨
      (r ∈ crossed cs a ∧ r ∉ crossed cs x) → r ∈ E) :
    ∃ v, cs.wordProd v = (cs.wordProd x)⁻¹ * cs.wordProd a ∧ v.length ≤ E.ncard := by
  obtain ⟨v, hv, hp, _⟩ := R.optimal ((cs.wordProd x)⁻¹ * cs.wordProd a)
  let g := fun r => cs.wordProd x * r * (cs.wordProd x)⁻¹
  have hg : Function.Injective g := by
    intro r s h
    exact mul_left_cancel (mul_right_cancel h)
  have sub : g '' crossed cs v ⊆ E := by
    rintro _ ⟨r, hr, rfl⟩
    apply he
    have hs := (R.separation v hv (cs.wordProd x) r).mp hr
    rw [hp, mul_inv_cancel_left] at hs
    rw [crossed_side R hx, crossed_side R ha]
    unfold g
    tauto
  refine ⟨v, hp, ?_⟩
  have h := Set.ncard_le_ncard sub hE
  rwa [Set.ncard_image_of_injective _ hg, crossed_count R v hv] at h

variable {R} (H : Barriers cs I R)

private theorem near_site {q x y : List B} (hq : Reduced cs q)
    (hop : paid I q = mI cs I (cs.wordProd q))
    (hw : x ++ y ∈ R.words) (he : cs.wordProd q = cs.wordProd (x ++ y))
    (hn : ¬ Straddled H.family H.D x y) :
    ∃ v, cs.wordProd v = (cs.wordProd x)⁻¹ * Site cs q (ideal H q (crossed cs x)) ∧
      v.length ≤ H.N + H.N := by
  classical
  let X := crossed cs x
  let Y := crossed cs q \ X
  let E := (X \ H.center q X) ∪ (Y \ H.center q Y)
  have sub : X ⊆ crossed cs q := by
    rw [same_crossed R hq (R.best _ hw).1 he]
    exact steps_prefix _ _ _
  have sy : Y ⊆ crossed cs q := fun _ h => h.1
  have fin := crossed_finite cs q
  have hE : E.Finite := ((fin.subset sub).sdiff).union ((fin.subset sy).sdiff)
  have card : E.ncard ≤ H.N + H.N :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add (H.loss q hq X sub) (H.loss q hq Y sy))
  have hx : Reduced cs x := (R.best x (R.factors [] x y hw)).1
  obtain ⟨a, ha, hk, _⟩ := split_best hq hop (ideal_closed H q X)
  have ha' (r : W) : r ∈ crossed cs a ↔ r ∈ crossed cs q ∧ r ∈ ideal H q X := by
    simp [crossed, hk, keep]
  have hd := ideal_disjoint H hq hw he hn
  have hh : ∀ r, (r ∈ crossed cs x ∧ r ∉ crossed cs a) ∨
      (r ∈ crossed cs a ∧ r ∉ crossed cs x) → r ∈ E := by
    rintro r (⟨hr, h⟩ | ⟨hr, h⟩)
    · exact Or.inl ⟨hr, fun h' => h ((ha' r).mpr ⟨sub hr, Or.inl h'⟩)⟩
    · obtain ⟨hr', hi⟩ := (ha' r).mp hr
      exact Or.inr ⟨⟨hr', h⟩, fun h' => hd r h' hi⟩
  obtain ⟨v, hv, hl⟩ := dist_bound R hx ha hE hh
  refine ⟨v, ?_, hl.trans card⟩
  change cs.wordProd v = _ * Site cs q (ideal H q X)
  rw [Site, ← hk, steps_value, hv]

end Nearby

section Visits
variable {cs : CoxeterSystem M W} {I : Finset B} {R : RootData cs I}
    (H : Barriers cs I R)

private abbrev Offset (cs : CoxeterSystem M W) (k : ℕ) :=
  {g : W // mI cs Finset.univ g ≤ k}

private theorem offset_finite (cs : CoxeterSystem M W) (k : ℕ) : Finite (Offset cs k) := by
  have h : ((Subgroup.closure (cs.simple '' {b | b ∉ (Finset.univ : Finset B)}) :
      Set W)).Finite := by
    simp
  exact (concrete_cost cs Finset.univ h).proper k

private def origin (cs : CoxeterSystem M W) (k : ℕ) : Offset cs k :=
  ⟨1, by rw [cost_one]; exact Nat.zero_le _⟩

private theorem empty_site (q : List B) :
    Site cs q (ideal H q (crossed cs [])) = 1 := by
  classical
  have h : ideal H q (crossed cs []) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro b (hb | ⟨c, hc, _⟩)
    · exact List.not_mem_nil (H.subset _ _ hb)
    · exact List.not_mem_nil (H.subset _ _ hc)
  simp [h, Site, keep]

private theorem last_cost {q : List B} (hq : Reduced cs q)
    (hop : paid I q = mI cs I (cs.wordProd q)) (X : Set W) :
    mI cs I (Site cs q (ideal H q X)) +
      mI cs I ((Site cs q (ideal H q X))⁻¹ * cs.wordProd q) =
      mI cs I (cs.wordProd q) := by
  obtain ⟨a, _, ha, _, he⟩ := split_best hq hop (ideal_closed H q X)
  rw [Site, ← ha, steps_value]
  exact he

private theorem walk {q : List B} (hq : Reduced cs q)
    (hop : paid I q = mI cs I (cs.wordProd q))
    (ts : List (List B)) (x : List B) (i : Offset cs (H.N + H.N))
    (hw : x ++ ts.flatten ∈ R.words) (he : cs.wordProd q = cs.wordProd (x ++ ts.flatten))
    (hp : Pieces H.family H.D x ts)
    (hi : cs.wordProd x * i.val = Site cs q (ideal H q (crossed cs x)))
    (h0 : ts = [] → i = origin cs (H.N + H.N)) :
    ∃ n, Route (mI cs I) Subtype.val (origin cs (H.N + H.N)) (ts.map cs.wordProd) i n ∧
      mI cs I (cs.wordProd x * i.val) + n = mI cs I (cs.wordProd q) := by
  induction ts generalizing x i with
  | nil =>
    refine ⟨0, ⟨h0 rfl, rfl⟩, ?_⟩
    simp [h0 rfl, origin, he]
  | cons t ts ih =>
    obtain ⟨_, hn, hp'⟩ := (show Within H.family H.D x t ts.flatten ∧
      ¬ Straddled H.family H.D (x ++ t) ts.flatten ∧ Pieces H.family H.D (x ++ t) ts from hp)
    have hw' : (x ++ t) ++ ts.flatten ∈ R.words := by simpa using hw
    have he' : cs.wordProd q = cs.wordProd ((x ++ t) ++ ts.flatten) := by
      simpa only [List.append_assoc, List.flatten_cons] using he
    have seg (j : Offset cs (H.N + H.N)) :
        i.val⁻¹ * cs.wordProd t * j.val =
          (cs.wordProd x * i.val)⁻¹ * (cs.wordProd (x ++ t) * j.val) := by
      rw [CoxeterSystem.wordProd_append]
      group
    by_cases hts : ts = []
    · subst ts
      let e := origin cs (H.N + H.N)
      have he'' : cs.wordProd (x ++ t) * e.val = cs.wordProd q := by
        simpa [e, origin] using he'.symm
      let b := mI cs I (i.val⁻¹ * cs.wordProd t * e.val)
      refine ⟨b + 0, ⟨e, 0, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
      dsimp only [b]
      rw [Nat.add_zero, seg, he'', hi]
      exact last_cost H hq hop _
    · obtain ⟨v, hv, hl⟩ := near_site H hq hop hw' he' hn
      have bound : mI cs Finset.univ (cs.wordProd v) ≤ H.N + H.N :=
        (cost_on_word cs Finset.univ v).trans ((List.length_filter_le ..).trans hl)
      let j : Offset cs (H.N + H.N) := ⟨cs.wordProd v, bound⟩
      have hj : cs.wordProd (x ++ t) * j.val =
          Site cs q (ideal H q (crossed cs (x ++ t))) := by
        change _ * cs.wordProd v = _
        rw [hv, mul_inv_cancel_left]
      obtain ⟨k, hk, hc⟩ := ih (x ++ t) j hw' he' hp' hj (fun h => (hts h).elim)
      let b := mI cs I (i.val⁻¹ * cs.wordProd t * j.val)
      refine ⟨b + k, ⟨j, k, hk, rfl⟩, ?_⟩
      have hcost := nested_best hq hop (ideal_closed H q _) (ideal_closed H q _)
        (ideal_mono H q (steps_prefix cs x t))
      dsimp only [b]
      rw [← Nat.add_assoc, seg, hi, hj, hcost, ← hj]
      exact hc

private theorem visits {ts : List (List B)} (hw : ts.flatten ∈ R.words)
    (hp : Pieces H.family H.D [] ts) :
    Route (mI cs I) Subtype.val (origin cs (H.N + H.N)) (ts.map cs.wordProd)
      (origin cs (H.N + H.N)) (mI cs I (Value cs.wordProd ts)) := by
  obtain ⟨q, hq, he, hc⟩ := R.optimal (cs.wordProd ts.flatten)
  have hop : paid I q = mI cs I (cs.wordProd q) := by rw [he]; exact hc
  obtain ⟨n, hn, h⟩ := walk H hq hop ts [] (origin cs _) hw he hp
    (by rw [empty_site, CoxeterSystem.wordProd_nil]; exact one_mul _) (fun _ => rfl)
  have h' : n = mI cs I (Value cs.wordProd ts) := by
    rw [value_flat]
    simpa only [CoxeterSystem.wordProd_nil, origin, one_mul, cost_one, zero_add, he] using h
  exact h' ▸ hn

end Visits

theorem mark_and_visit (cs : CoxeterSystem M W) (I : Finset B)
    (R : RootData cs I) (H : Barriers cs I R) :
    Nonempty (Parsing cs I) := by
  obtain ⟨n, δ, s, A, ha⟩ := R.regular
  refine ⟨{ P := cutParser R.words H.family H.D δ s A
            localWords := parser_local H δ s A ha
            reps := parser_reps H δ s A ha
            J := Offset cs (H.N + H.N)
            finite := offset_finite cs _
            d := Subtype.val
            e := origin cs _
            base := rfl
            visit := ?_ }⟩
  intro ts ht
  obtain ⟨hw, hp⟩ := (parser_spec H δ s A ha ts).mp ht
  exact visits H hw hp

-- Rational series and finite partitions of the words.
private theorem ct_add {s t : PowerSeries ℚ} (hs : Fraction s) (ht : Fraction t) :
    Fraction (s + t) := by
  obtain ⟨p, q, hq, hp⟩ := hs
  obtain ⟨r, u, hu, hr⟩ := ht
  refine ⟨u * p + q * r, q * u, mul_ne_zero hq hu, ?_⟩
  simp only [Polynomial.coe_mul, Polynomial.coe_add, ← hp, ← hr]
  ring

private theorem ct_sub {s t : PowerSeries ℚ} (hs : Fraction s) (ht : Fraction t) :
    Fraction (s - t) := by
  obtain ⟨p, q, hq, hp⟩ := hs
  obtain ⟨r, u, hu, hr⟩ := ht
  refine ⟨u * p - q * r, q * u, mul_ne_zero hq hu, ?_⟩
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, ← hp, ← hr]
  ring

private theorem ct_zero : Fraction 0 :=
  ⟨0, 1, one_ne_zero, by simp⟩

private theorem ct_union {X : Type} (R T : X → ℕ → Prop)
    (hR : ∀ k, {x | R x k}.Finite) (hT : ∀ k, {x | T x k}.Finite) :
    SeriesOf (fun x k => R x k ∨ T x k) =
      SeriesOf R + SeriesOf T - SeriesOf (fun x k => R x k ∧ T x k) := by
  rw [eq_sub_iff_add_eq]
  ext k
  simp only [SeriesOf, map_add, PowerSeries.coeff_mk]
  have h := Set.ncard_union_add_ncard_inter _ _ (hR k) (hT k)
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact congrArg (fun n : ℕ => (n : ℚ)) h

private theorem ct_disjoint {X : Type} (R T : X → ℕ → Prop)
    (hR : ∀ k, {x | R x k}.Finite) (hT : ∀ k, {x | T x k}.Finite)
    (hd : ∀ x k, R x k → T x k → False) :
    SeriesOf (fun x k => R x k ∨ T x k) = SeriesOf R + SeriesOf T := by
  rw [ct_union R T hR hT]
  have e : SeriesOf (fun x k => R x k ∧ T x k) = 0 := by
    ext k
    have h : {x | R x k ∧ T x k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun x hx => hd x k hx.1 hx.2)
    simp [SeriesOf, h]
  rw [e, sub_zero]

private theorem ct_partition {X Y : Type} [Finite Y] (R : X → ℕ → Prop) (f : X → Y)
    (hR : ∀ k, {x | R x k}.Finite)
    (hf : ∀ y, Fraction (SeriesOf (fun x k => R x k ∧ f x = y))) :
    Fraction (SeriesOf R) := by
  classical
  let instY := Fintype.ofFinite Y
  suffices ∀ s : Finset Y, Fraction (SeriesOf (fun x k => R x k ∧ f x ∈ s)) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hz : SeriesOf (fun x k => R x k ∧ f x ∈ (∅ : Finset Y)) = 0 := by
      ext
      simp [SeriesOf]
    rw [hz]
    exact ct_zero
  | @insert y s hy ih =>
    have he : (fun x k => R x k ∧ f x ∈ insert y s) =
        (fun x k => (R x k ∧ f x = y) ∨ (R x k ∧ f x ∈ s)) := by
      funext x k
      simp only [Finset.mem_insert, and_or_left]
    rw [he, ct_disjoint (fun x k => R x k ∧ f x = y) (fun x k => R x k ∧ f x ∈ s)
      (fun k => (hR k).subset (fun _ h => h.1))
      (fun k => (hR k).subset (fun _ h => h.1))
      (fun _ _ h₁ h₂ => hy (h₁.2 ▸ h₂.2))]
    exact ct_add (hf y) ih

omit [Fintype B] in
private theorem ct_move_finite {J : Type} [Finite J] (cs : CoxeterSystem M W)
    (I : Finset B) (hm : CostLaw (mI cs I)) (d : J → W) (v w : J → ℕ)
    (L : Set (List B)) (hi : Set.InjOn cs.wordProd L) (k : ℕ) :
    {t | t ∈ L ∧ Move (mI cs I) d v w (cs.wordProd t) k}.Finite := by
  let P : J × J → Set W :=
    fun p => {x | mI cs I x ≤ mI cs I (d p.1) + k + mI cs I (d p.2)⁻¹}
  have hP : (⋃ p, P p).Finite := Set.finite_iUnion fun _ => hm.proper _
  refine Set.Finite.of_finite_image (f := cs.wordProd) ?_ (hi.mono (fun _ ht => ht.1))
  apply hP.subset
  rintro _ ⟨t, ⟨_, ⟨h, hh⟩, hmin⟩, rfl⟩
  obtain ⟨g, hg⟩ := (hmin h).2
  rw [hh, add_zero] at hg
  apply Set.mem_iUnion.mpr
  refine ⟨(g, h), ?_⟩
  have ha := hm.mul (d g) ((d g)⁻¹ * cs.wordProd t * d h)
  rw [← mul_assoc, mul_inv_cancel_left] at ha
  have hb := hm.mul (cs.wordProd t * d h) (d h)⁻¹
  rw [mul_inv_cancel_right] at hb
  change mI cs I (cs.wordProd t) ≤ mI cs I (d g) + k + mI cs I (d h)⁻¹
  omega

section
variable {A : Type} [AddCancelCommMonoid A]

-- Count distinct points at each degree of an additive grading.
private noncomputable def ctSer (d : A →+ ℕ) (S : Set A) :=
  SeriesOf (fun x k => x ∈ S ∧ d x = k)

private def ctFin (d : A →+ ℕ) (S : Set A) :=
  ∀ k, {x | x ∈ S ∧ d x = k}.Finite

private theorem ctFin.mono {d : A →+ ℕ} {S T : Set A} (hs : ctFin d S)
    (ht : T ⊆ S) : ctFin d T :=
  fun k => (hs k).subset (fun _ h => ⟨ht h.1, h.2⟩)

private theorem ctSer_empty (d : A →+ ℕ) : ctSer d ∅ = 0 := by
  ext
  simp [ctSer, SeriesOf]

private theorem ctSer_union {d : A →+ ℕ} {S T : Set A} (hs : ctFin d S) (ht : ctFin d T) :
    ctSer d (S ∪ T) = ctSer d S + ctSer d T - ctSer d (S ∩ T) := by
  have e : (fun x k => x ∈ S ∪ T ∧ d x = k) =
      (fun x k => (x ∈ S ∧ d x = k) ∨ (x ∈ T ∧ d x = k)) := by
    funext x k
    simp only [Set.mem_union, or_and_right]
  have g : (fun x k => x ∈ S ∩ T ∧ d x = k) =
      (fun x k => (x ∈ S ∧ d x = k) ∧ (x ∈ T ∧ d x = k)) := by
    funext x k
    simp only [Set.mem_inter_iff]
    exact propext (by tauto)
  unfold ctSer
  rw [e, g]
  exact ct_union _ _ hs ht

set_option maxHeartbeats 1200000 in
private theorem ctSer_finite (d : A →+ ℕ) (S : Set A) (hs : S.Finite) :
    Fraction (ctSer d S) := by
  classical
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    rw [ctSer_empty]
    exact ct_zero
  | @insert a s ha hfin ih =>
    have he : ctSer d {a} = ((Polynomial.X ^ d a : Polynomial ℚ) : PowerSeries ℚ) := by
      ext k
      by_cases hk : d a = k
      · subst k
        have hz : {x | x ∈ ({a} : Set A) ∧ d x = d a} = {a} := by
          ext x
          exact ⟨fun h => h.1, fun h => ⟨h, congrArg d (show x = a from h)⟩⟩
        simp only [ctSer, SeriesOf, PowerSeries.coeff_mk, hz, Set.ncard_singleton,
          Nat.cast_one, Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_self]
      · have hz : {x | x ∈ ({a} : Set A) ∧ d x = k} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.notMem_empty, iff_false]
          rintro ⟨rfl, hk'⟩
          exact hk hk'
        simp only [ctSer, SeriesOf, PowerSeries.coeff_mk, hz, Set.ncard_empty, Nat.cast_zero,
          Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow, if_neg (Ne.symm hk)]
    have hi : ({a} : Set A) ∩ s = ∅ := by simp [ha]
    rw [← Set.singleton_union, ctSer_union (fun k =>
      (Set.finite_singleton a).subset (fun _ h => h.1))
      (fun k => hfin.subset (fun _ h => h.1)), hi, ctSer_empty, sub_zero, he]
    exact ct_add ⟨Polynomial.X ^ d a, 1, one_ne_zero, by simp⟩ ih

private theorem ctSer_shift (d : A →+ ℕ) (S : Set A) (a : A) :
    ctSer d ((a + ·) '' S) =
      ((Polynomial.X ^ d a : Polynomial ℚ) : PowerSeries ℚ) * ctSer d S := by
  ext k
  by_cases h : d a ≤ k
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    have he : {x | x ∈ (a + ·) '' S ∧ d x = d a + i} =
        (a + ·) '' {x | x ∈ S ∧ d x = i} := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hdy⟩
        exact ⟨y, ⟨hy, by simpa using hdy⟩, rfl⟩
      · rintro ⟨y, ⟨hy, rfl⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, map_add _ _ _⟩
    rw [Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_mul', if_pos h,
      Nat.add_sub_cancel_left]
    simp only [ctSer, SeriesOf, PowerSeries.coeff_mk, he,
      Set.ncard_image_of_injective _ (show Function.Injective (a + ·) from fun _ _ h => add_left_cancel h)]
  · have he : {x | x ∈ (a + ·) '' S ∧ d x = k} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨⟨y, _, rfl⟩, rfl⟩
      exact h (by simp)
    rw [Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_mul', if_neg h]
    simp only [ctSer, SeriesOf, PowerSeries.coeff_mk, he, Set.ncard_empty, Nat.cast_zero]

private theorem ct_clear {n : ℕ} (hn : 0 < n) (s : PowerSeries ℚ)
    (h : Fraction (s - ((Polynomial.X ^ n : Polynomial ℚ) : PowerSeries ℚ) * s)) :
    Fraction s := by
  obtain ⟨p, q, hq, he⟩ := h
  have hn' : (1 - Polynomial.X ^ n : Polynomial ℚ) ≠ 0 := by
    intro hz
    have := congrArg (fun p : Polynomial ℚ => p.eval 0) hz
    simp [zero_pow hn.ne'] at this
  refine ⟨p, q * (1 - Polynomial.X ^ n), mul_ne_zero hq hn', ?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, mul_assoc, sub_mul, one_mul]
  exact he

private def ctStable (S : Set A) (P : AddSubmonoid A) : Prop :=
  ∀ x ∈ S, ∀ p ∈ P, x + p ∈ S

private def ctSpan (S : Set A) (P : AddSubmonoid A) : Prop :=
  ∃ F : Set A, F.Finite ∧ S = {x | ∃ f ∈ F, ∃ p ∈ P, f + p = x}

private theorem ctSpan.stable {S : Set A} {P : AddSubmonoid A} (h : ctSpan S P) :
    ctStable S P := by
  obtain ⟨F, _, rfl⟩ := h
  rintro _ ⟨f, hf, x, hx, rfl⟩ y hy
  exact ⟨f, hf, x + y, P.add_mem hx hy, (add_assoc _ _ _).symm⟩

private theorem ctSpan.finite_bot {S : Set A} (h : ctSpan S ⊥) : S.Finite := by
  obtain ⟨F, hF, rfl⟩ := h
  apply hF.subset
  rintro _ ⟨f, hf, p, hp, rfl⟩
  simpa [show p = 0 from hp] using hf

private theorem ct_split [DecidableEq A] {S : Set A} {t : Finset A} {a : A}
    (h : ctSpan S (AddSubmonoid.closure (↑(insert a t) : Set A))) :
    ∃ T, ctSpan T (AddSubmonoid.closure (t : Set A)) ∧
      S = T ∪ ((a + ·) '' S) := by
  classical
  have hs := h.stable
  obtain ⟨F, hF, hS⟩ := h
  let P := AddSubmonoid.closure (t : Set A)
  let Q := AddSubmonoid.closure (↑(insert a t) : Set A)
  have hp : P ≤ Q :=
    AddSubmonoid.closure_mono (by simp)
  have ha : a ∈ Q := AddSubmonoid.subset_closure (by simp)
  have split (x : A) (hx : x ∈ Q) : x ∈ P ∨ ∃ y ∈ Q, x = a + y := by
    induction hx using AddSubmonoid.closure_induction with
    | zero => exact Or.inl P.zero_mem
    | mem x hx =>
      simp only [Finset.mem_coe, Finset.mem_insert] at hx
      rcases hx with rfl | h
      · exact Or.inr ⟨0, Q.zero_mem, (add_zero _).symm⟩
      · exact Or.inl (AddSubmonoid.subset_closure h)
    | add x y hx hy ihx ihy =>
      rcases ihx with ihx | ⟨z, hz, rfl⟩
      · rcases ihy with ihy | ⟨z, hz, rfl⟩
        · exact Or.inl (P.add_mem ihx ihy)
        · exact Or.inr ⟨x + z, Q.add_mem hx hz, add_left_comm _ _ _⟩
      · exact Or.inr ⟨z + y, Q.add_mem hz hy, add_assoc _ _ _⟩
  refine ⟨{x | ∃ f ∈ F, ∃ p ∈ P, f + p = x}, ⟨F, hF, rfl⟩, ?_⟩
  ext x
  constructor
  · intro hx
    rw [hS] at hx
    obtain ⟨f, hf, p, hq, rfl⟩ := hx
    rcases split p hq with h | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨f, hf, p, h, rfl⟩
    · exact Or.inr ⟨f + y, (Set.ext_iff.mp hS _).mpr ⟨f, hf, y, hy, rfl⟩, add_left_comm _ _ _⟩
  · rintro (⟨f, hf, p, hq, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [hS]
      exact ⟨f, hf, p, hp hq, rfl⟩
    · change a + y ∈ S
      rw [add_comm a y]
      exact hs y hy a ha

private theorem ct_noshift [DecidableEq A] {S : Set A} (d : A →+ ℕ)
    (hfin : ctFin d S) (t : Finset A) (a : A) (ha : d a = 0)
    (hs : ctSpan S (AddSubmonoid.closure (↑(insert a t) : Set A))) :
    ctSpan S (AddSubmonoid.closure (t : Set A)) := by
  classical
  let P := AddSubmonoid.closure (t : Set A)
  let Q := AddSubmonoid.closure (↑(insert a t) : Set A)
  have hp : P ≤ Q := AddSubmonoid.closure_mono (by simp)
  have hst := hs.stable
  obtain ⟨F, hF, hS⟩ := hs
  let G := ⋃ f ∈ F, {x | x ∈ S ∧ d x = d f}
  refine ⟨G, hF.biUnion (fun f _ => hfin (d f)), ?_⟩
  ext x
  constructor
  · intro hx
    rw [hS] at hx
    obtain ⟨f, hf, p, hq, rfl⟩ := hx
    have split (z : A) (hz : z ∈ Q) :
        ∃ y ∈ Q, d y = 0 ∧ ∃ u ∈ P, y + u = z := by
      induction hz using AddSubmonoid.closure_induction with
      | zero => exact ⟨0, Q.zero_mem, map_zero _, 0, P.zero_mem, add_zero _⟩
      | mem z hz =>
        have hz' : z ∈ Q := AddSubmonoid.subset_closure hz
        simp only [Finset.mem_coe, Finset.mem_insert] at hz
        rcases hz with rfl | h
        · exact ⟨_, hz', ha, 0, P.zero_mem, add_zero _⟩
        · exact ⟨0, Q.zero_mem, map_zero _, _, AddSubmonoid.subset_closure h, zero_add _⟩
      | add x y _ _ hx hy =>
        obtain ⟨u, hu, hdu, v, hv, rfl⟩ := hx
        obtain ⟨w, hw, hdw, z, hz, rfl⟩ := hy
        exact ⟨u + w, Q.add_mem hu hw, by simp [hdu, hdw], v + z, P.add_mem hv hz,
          add_add_add_comm _ _ _ _⟩
    obtain ⟨y, hy, hdy, u, hu, rfl⟩ := split p hq
    refine ⟨f + y, Set.mem_biUnion hf ⟨?_, by simp [hdy]⟩, u, hu, add_assoc _ _ _⟩
    rw [hS]
    exact ⟨f, hf, y, hy, rfl⟩
  · rintro ⟨g, hg, p, hp', rfl⟩
    obtain ⟨f, _, hgs, _⟩ := Set.mem_iUnion₂.mp hg
    exact hst _ hgs _ (hp hp')

-- Extract a subsequence whose forward differences belong to the period monoid.
private def CtSeq (D : Set A) (P : AddSubmonoid A) : Prop :=
  ∀ f : ℕ → A, (∀ i, f i ∈ D) →
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j, i ≤ j → ∃ p ∈ P, f (g i) + p = f (g j)

private theorem ctNatSeq (f : ℕ → ℕ) : ∃ g : ℕ → ℕ, StrictMono g ∧ Monotone (f ∘ g) := by
  have least (n : ℕ) : ∃ i : ℕ, n ≤ i ∧ ∀ j, n ≤ j → f i ≤ f j := by
    let S := {m | ∃ j, n ≤ j ∧ f j = m}
    have hS : S.Nonempty := ⟨_, n, le_rfl, rfl⟩
    obtain ⟨i, hi, he⟩ := Nat.sInf_mem hS
    exact ⟨i, hi, fun j hj => he.le.trans (Nat.sInf_le (s := S) ⟨j, hj, rfl⟩)⟩
  choose m hm h using least
  let g : ℕ → ℕ := Nat.rec (m 0) (fun _ i => m (i + 1))
  have hg (i : ℕ) : g (i + 1) = m (g i + 1) := rfl
  have hg' : StrictMono g := strictMono_nat_of_lt_succ fun i => hm (g i + 1)
  refine ⟨g, hg', monotone_nat_of_le_succ ?_⟩
  intro i
  change f (g i) ≤ f (g (i + 1))
  cases i with
  | zero => exact h 0 _ (Nat.zero_le _)
  | succ i =>
    have hle : g (i + 1) ≤ g (i + 1 + 1) := hg'.monotone (Nat.le_succ (i + 1))
    rw [hg i] at hle
    exact h (g i + 1) _ ((hm (g i + 1)).trans hle)

omit [AddCancelCommMonoid A] in
private theorem ctConstSeq (F : Set A) (hF : F.Finite) (f : ℕ → A) (hf : ∀ i, f i ∈ F) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j, f (g i) = f (g j) := by
  classical
  induction F, hF using Set.Finite.induction_on generalizing f with
  | empty => exact False.elim (hf 0)
  | @insert x F hx hF ih =>
    by_cases h : ∀ n : ℕ, ∃ m, n ≤ m ∧ f m = x
    · choose u hu he using h
      let g : ℕ → ℕ := Nat.rec (u 0) (fun _ i => u (i + 1))
      have hg (i : ℕ) : f (g i) = x := by
        cases i with
        | zero => exact he 0
        | succ i => exact he (g i + 1)
      exact ⟨g, strictMono_nat_of_lt_succ fun i => hu (g i + 1),
        fun i j => (hg i).trans (hg j).symm⟩
    · push Not at h
      obtain ⟨n, hn⟩ := h
      obtain ⟨g, hg, he⟩ := ih (fun i => f (n + i)) (fun i =>
        (Set.mem_insert_iff.mp (hf _)).resolve_left (hn _ (Nat.le_add_right _ _)))
      exact ⟨fun i => n + g i, fun _ _ h => Nat.add_lt_add_left (hg h) _, he⟩

set_option maxHeartbeats 1200000 in
private theorem ctSeq_gen (P : AddSubmonoid A) (hP : P.FG) : CtSeq P P := by
  classical
  obtain ⟨s, rfl⟩ := hP
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, AddSubmonoid.closure_empty]
    intro f hf
    exact ⟨id, strictMono_id, fun i j _ => ⟨0, zero_mem _,
      by simp [show f i = 0 from hf i, show f j = 0 from hf j]⟩⟩
  | @insert a s ha ih =>
    let P := AddSubmonoid.closure (s : Set A)
    let Q := AddSubmonoid.closure (↑(insert a s) : Set A)
    have le : P ≤ Q := AddSubmonoid.closure_mono (by simp)
    have hq : a ∈ Q := AddSubmonoid.subset_closure (by simp)
    have split (x : A) (hx : x ∈ Q) : ∃ k : ℕ, ∃ y ∈ P, x = k • a + y := by
      induction hx using AddSubmonoid.closure_induction with
      | zero => exact ⟨0, 0, P.zero_mem, by simp⟩
      | mem x hx =>
        simp only [Finset.mem_coe, Finset.mem_insert] at hx
        rcases hx with rfl | h
        · exact ⟨1, 0, P.zero_mem, by simp⟩
        · exact ⟨0, x, AddSubmonoid.subset_closure h, by simp⟩
      | add x y _ _ hi hj =>
        obtain ⟨i, u, hu, rfl⟩ := hi
        obtain ⟨j, v, hv, rfl⟩ := hj
        exact ⟨i + j, u + v, P.add_mem hu hv, by rw [add_smul, add_add_add_comm]⟩
    intro f hf
    choose k y hy he using fun n => split (f n) (hf n)
    obtain ⟨g, hg, hg'⟩ := ih y hy
    obtain ⟨t, ht, ht'⟩ := ctNatSeq (k ∘ g)
    refine ⟨g ∘ t, hg.comp ht, ?_⟩
    intro i j hij
    obtain ⟨p, hp, h⟩ := hg' (t i) (t j) (ht.monotone hij)
    obtain ⟨r, hr⟩ : ∃ r, k (g (t j)) = k (g (t i)) + r :=
      Nat.exists_eq_add_of_le (ht' hij)
    refine ⟨r • a + p, Q.add_mem (Q.nsmul_mem hq _) (le hp), ?_⟩
    simp only [Function.comp_apply, he, hr, add_smul, add_add_add_comm
      (k (g (t i)) • a) (y (g (t i))) (r • a) p, h]

private theorem ctSeq_span {D : Set A} {P : AddSubmonoid A} (hd : ctSpan D P)
    (hp : P.FG) : CtSeq D P := by
  obtain ⟨F, hF, rfl⟩ := hd
  intro f hf
  change ∀ i, ∃ x ∈ F, ∃ p ∈ P, x + p = f i at hf
  choose x hx p hm he using hf
  obtain ⟨g, hg, heq⟩ := ctConstSeq F hF x hx
  obtain ⟨t, ht, hle⟩ := ctSeq_gen P hp (p ∘ g) (fun n => hm _)
  refine ⟨g ∘ t, hg.comp ht, ?_⟩
  intro i j hij
  obtain ⟨u, hu, h⟩ := hle i j hij
  refine ⟨u, hu, ?_⟩
  simp only [Function.comp_apply]
  rw [← he, ← he, add_assoc, heq (t i) (t j)]
  exact congrArg (x (g (t j)) + ·) h

private theorem CtSeq.inter {S T : Set A} {P Q : AddSubmonoid A} (h : CtSeq S P)
    (g : CtSeq T Q) : CtSeq (S ∩ T) (P ⊓ Q) := by
  intro f hf
  obtain ⟨k, hk, he⟩ := h f (fun i => (hf i).1)
  obtain ⟨l, hl, he'⟩ := g (f ∘ k) (fun i => (hf _).2)
  refine ⟨k ∘ l, hk.comp hl, ?_⟩
  intro i j hij
  obtain ⟨p, hp, he⟩ := he _ _ (hl.monotone hij)
  obtain ⟨q, hq, he'⟩ := he' _ _ hij
  have hpq : p = q := add_left_cancel (he.trans he'.symm)
  exact ⟨p, ⟨hp, hpq.symm ▸ hq⟩, he⟩

private theorem CtSeq.cover {S D : Set A} {P : AddSubmonoid A} (h : CtSeq S P)
    (hD : D ⊆ S) :
    ∃ F : Finset A, (↑F : Set A) ⊆ D ∧ ∀ x ∈ D, ∃ y ∈ F, ∃ p ∈ P, y + p = x := by
  classical
  by_contra! contra
  let X := {F : Finset A // (↑F : Set A) ⊆ D}
  choose b hb hb' using fun F : X => contra F.val F.property
  let step : X → X := fun F =>
    ⟨insert (b F) F.val, by
      simp only [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hb F, F.property⟩⟩
  let f : ℕ → X := Nat.rec ⟨∅, by simp⟩ (fun _ F => step F)
  have grow : Monotone (fun i => (f i).val) :=
    monotone_nat_of_le_succ fun i => Finset.subset_insert _ _
  obtain ⟨g, hg, he⟩ := h (fun n => b (f n)) (fun n => hD (hb _))
  obtain ⟨p, hp, h⟩ := he 0 1 (by decide)
  have hmem : b (f (g 0)) ∈ (f (g 0 + 1)).val := Finset.mem_insert_self _ _
  have hm : b (f (g 0)) ∈ (f (g 1)).val := grow (show g 0 + 1 ≤ g 1 from hg (by decide : 0 < 1)) hmem
  exact hb' (f (g 1)) _ hm _ hp h

private theorem ctSpan_sub {S D : Set A} {P : AddSubmonoid A} (h : CtSeq S P)
    (hD : D ⊆ S) (h' : ctStable D P) : ctSpan D P := by
  obtain ⟨F, hf, he⟩ := h.cover hD
  refine ⟨↑F, F.finite_toSet, Set.Subset.antisymm (fun _ hx => he _ hx) ?_⟩
  rintro _ ⟨y, hy, p, hp, rfl⟩
  exact h' y (hf hy) p hp

-- Remove one generator a. At positive degree the two series on the right
-- of (1 - X^(d a)) H(S) = H(T) - H(T ∩ (a + S)) use the smaller monoid.
set_option maxHeartbeats 1200000 in
private theorem ctSpan_fraction (d : A →+ ℕ) (S : Set A) (P : AddSubmonoid A)
    (hp : P.FG) (hs : ctSpan S P) (hf : ctFin d S) : Fraction (ctSer d S) := by
  classical
  obtain ⟨t, rfl⟩ := hp
  induction t using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.coe_empty, AddSubmonoid.closure_empty] at hs
    exact ctSer_finite d S hs.finite_bot
  | @insert a t ha ih =>
    by_cases hd : d a = 0
    · exact ih S hf (ct_noshift d hf t a hd hs)
    obtain ⟨T, ht, he⟩ := ct_split hs
    have htS : T ⊆ S := fun x hx => (Set.ext_iff.mp he x).mpr (Or.inl hx)
    have haS : (a + ·) '' S ⊆ S := by
      intro x hx
      exact (Set.ext_iff.mp he x).mpr (Or.inr hx)
    have hst : ctStable ((a + ·) '' S) (AddSubmonoid.closure (t : Set A)) := by
      rintro _ ⟨x, hx, rfl⟩ p hp
      exact ⟨x + p, hs.stable x hx p (AddSubmonoid.closure_mono
        (show (t : Set A) ⊆ ↑(insert a t : Finset A) by simp) hp), (add_assoc _ _ _).symm⟩
    have hi := ctSpan_sub (ctSeq_span ht ⟨t, rfl⟩) (D := T ∩ ((a + ·) '' S)) Set.inter_subset_left
      (fun x hx p h => ⟨ht.stable x hx.1 p h, hst x hx.2 p h⟩)
    have hr := ct_sub (ih T (hf.mono htS) ht)
      (ih _ (hf.mono (Set.inter_subset_left.trans htS)) hi)
    have heq := ctSer_union (hf.mono htS) (hf.mono haS)
    rw [← he, ctSer_shift] at heq
    apply ct_clear (Nat.pos_of_ne_zero hd)
    rw [show ctSer d S - ((Polynomial.X ^ d a : Polynomial ℚ) : PowerSeries ℚ) * ctSer d S =
        ctSer d T - ctSer d (T ∩ ((a + ·) '' S)) by linear_combination heq]
    exact hr

private def CtNice (S : Set A) := ∃ P : AddSubmonoid A, ctStable S P ∧ CtSeq S P ∧ CtSeq P P

private theorem CtNice.inter {S T : Set A} (h : CtNice S) (g : CtNice T) :
    CtNice (S ∩ T) := by
  obtain ⟨P, h₁, h₂, h₃⟩ := h
  obtain ⟨Q, g₁, g₂, g₃⟩ := g
  exact ⟨P ⊓ Q, fun x hx p hp => ⟨h₁ _ hx.1 _ hp.1, g₁ _ hx.2 _ hp.2⟩,
    h₂.inter g₂, h₃.inter g₃⟩

set_option maxHeartbeats 1200000 in
private theorem ctNice_fraction (d : A →+ ℕ) (S : Set A) (h : CtNice S)
    (hf : ctFin d S) : Fraction (ctSer d S) := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
  · rw [hS, ctSer_empty]
    exact ct_zero
  obtain ⟨P, hs, hv, hp⟩ := h
  have h0 : {a | a ∈ P ∧ d a = 0}.Finite := by
    have hsub : (x + ·) '' {a | a ∈ P ∧ d a = 0} ⊆ {a | a ∈ S ∧ d a = d x} := by
      rintro _ ⟨a, ⟨ha, hd⟩, rfl⟩
      exact ⟨hs _ hx _ ha, by simp [hd]⟩
    exact ((hf _).subset hsub).of_finite_image (show Function.Injective (x + ·) from fun _ _ h => add_left_cancel h).injOn
  obtain ⟨F, hF, he⟩ := hp.cover (D := {p | p ∈ P ∧ 0 < d p}) (fun _ h => h.1)
  have fg : P.FG := by
    let U := F ∪ h0.toFinset
    refine ⟨U, le_antisymm (AddSubmonoid.closure_le.mpr ?_) ?_⟩
    · intro p h
      rcases Finset.mem_union.mp h with h | h
      · exact (hF h).1
      · exact (h0.mem_toFinset.mp h).1
    · intro p h
      suffices ∀ n a, d a = n → a ∈ P → a ∈ AddSubmonoid.closure (U : Set A) from
        this _ p rfl h
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro a e ha
        rcases Nat.eq_zero_or_pos (d a) with hz | hz
        · exact AddSubmonoid.subset_closure (Finset.mem_union_right F
            (h0.mem_toFinset.mpr ⟨ha, hz⟩))
        · obtain ⟨y, hy, z, hz', rfl⟩ := he a ⟨ha, hz⟩
          have hy' := (hF hy).2
          rw [map_add] at e
          exact AddSubmonoid.add_mem _
            (AddSubmonoid.subset_closure (Finset.mem_union_left _ hy))
            (ih (d z) (by omega) z rfl hz')
  exact ctSpan_fraction d S P fg (ctSpan_sub hv (Set.Subset.refl _) hs) hf

private theorem ctNice_linear {S : Set A} (h : IsLinearSet S) : CtNice S := by
  obtain ⟨a, t, ht, he⟩ := h
  let P := AddSubmonoid.closure t
  have hp : P.FG := ⟨ht.toFinset, by simp [P]⟩
  have hs : ctSpan S P := by
    refine ⟨{a}, Set.finite_singleton _, ?_⟩
    rw [he]
    ext x
    constructor
    · rintro ⟨p, hp, e⟩
      exact ⟨a, rfl, p, hp, e⟩
    · rintro ⟨_, rfl, p, hp, e⟩
      exact ⟨p, hp, e⟩
  exact ⟨P, hs.stable, ctSeq_span hs hp, ctSeq_gen P hp⟩

private theorem ctSL_fraction [AddMonoid.FG A] {S : Set A} (d : A →+ ℕ)
    (hs : IsSemilinearSet S) (hf : ctFin d S) : Fraction (ctSer d S) := by
  classical
  obtain ⟨F, hF, hL, rfl⟩ := hs
  suffices ∀ (D : Set A), CtNice D →
      ctFin d (D ∩ ⋃₀ F) → Fraction (ctSer d (D ∩ ⋃₀ F)) by
    have hu : CtNice (Set.univ : Set A) := ctNice_linear IsLinearSet.univ
    simpa using this Set.univ hu (by simpa using hf)
  clear hf
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    intro D hD hfin
    rw [Set.sUnion_empty, Set.inter_empty, ctSer_empty]
    exact ct_zero
  | @insert s F hsF hF ih =>
    intro D hD hfin
    have him := hD.inter (ctNice_linear (hL s (Set.mem_insert _ _)))
    have hi := ih (fun t ht => hL t (Set.mem_insert_of_mem s ht))
    rw [Set.sUnion_insert, Set.inter_union_distrib_left] at hfin ⊢
    have h₁ := hfin.mono Set.subset_union_left
    have h₂ := hfin.mono Set.subset_union_right
    rw [ctSer_union h₁ h₂, show D ∩ s ∩ (D ∩ ⋃₀ F) = D ∩ s ∩ ⋃₀ F by
      ext x
      simp [and_assoc, and_left_comm, and_comm]]
    exact ct_sub (ct_add (ctNice_fraction d _ him h₁) (hi D hD h₂))
      (hi _ him (h₁.mono Set.inter_subset_left))

end

section
variable {Q X A : Type} [AddCommMonoid A]

-- U is the allowed set of intermediate states. Endpoints are unrestricted.
private inductive CtWalk (step : Q → X → Q) (cost : Q → X → A) (U : Set Q) :
    Q → Q → A → Prop
  | nil (q) : CtWalk step cost U q q 0
  | edge (q b) : CtWalk step cost U q (step q b) (cost q b)
  | join {q r s a b} (hr : r ∈ U) (h : CtWalk step cost U q r a)
      (g : CtWalk step cost U r s b) : CtWalk step cost U q s (a + b)

private theorem CtWalk.mono {step : Q → X → Q} {cost : Q → X → A} {U V : Set Q}
    {q r a} (h : CtWalk step cost U q r a) (hu : U ⊆ V) :
    CtWalk step cost V q r a := by
  induction h with
  | nil => exact .nil _
  | edge => exact .edge _ _
  | join hr _ _ h g => exact .join (hu hr) h g

open scoped Pointwise in
set_option maxHeartbeats 1200000 in
private theorem ctWalk_step (step : Q → X → Q) (cost : Q → X → A) (U : Set Q)
    (m q r : Q) :
    {a | CtWalk step cost (insert m U) q r a} =
      {a | CtWalk step cost U q r a} ∪
        ({a | CtWalk step cost U q m a} +
        (AddSubmonoid.closure {a | CtWalk step cost U m m a} : Set A) +
        {a | CtWalk step cost U m r a}) := by
  let M := AddSubmonoid.closure {a | CtWalk step cost U m m a}
  have loop {a : A} (h : CtWalk step cost U m m a) : a ∈ M :=
    AddSubmonoid.subset_closure h
  ext x
  constructor
  · intro h
    change CtWalk step cost (insert m U) q r x at h
    induction h with
    | nil => exact Or.inl (.nil _)
    | edge => exact Or.inl (.edge _ _)
    | @join q z r a b hz _ _ ih ig =>
      rcases ih with ha | ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩ <;>
        rcases ig with hb | ⟨_, ⟨i, hi, j, hj, rfl⟩, k, hk, rfl⟩ <;>
        rcases hz with rfl | hz
      · exact Or.inr ⟨_, ⟨a, ha, 0, M.zero_mem, rfl⟩, b, hb, by simp⟩
      · exact Or.inl (.join hz ha hb)
      · exact Or.inr ⟨_, ⟨a, ha, i + j, M.add_mem (loop hi) hj, rfl⟩, k, hk, by simp [add_assoc]⟩
      · exact Or.inr ⟨_, ⟨_, CtWalk.join hz ha hi, j, hj, rfl⟩, k, hk, by simp [add_assoc]⟩
      · exact Or.inr ⟨_, ⟨u, hu, v + w, M.add_mem hv (loop hw), rfl⟩, b, hb, by simp [add_assoc]⟩
      · exact Or.inr ⟨_, ⟨u, hu, v, hv, rfl⟩, _, CtWalk.join hz hw hb, by simp [add_assoc]⟩
      · exact Or.inr ⟨_, ⟨u, hu, v + w + i + j,
          M.add_mem (M.add_mem (M.add_mem hv (loop hw)) (loop hi)) hj, rfl⟩, k, hk,
          by simp [add_assoc]⟩
      · exact Or.inr ⟨_, ⟨u, hu, v + (w + i) + j,
          M.add_mem (M.add_mem hv (loop (.join hz hw hi))) hj, rfl⟩, k, hk,
          by simp [add_assoc]⟩
  · have hu : U ⊆ insert m U := Set.subset_insert _ _
    have hm : m ∈ insert m U := Set.mem_insert _ _
    rintro (h | ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩)
    · exact CtWalk.mono h hu
    · have hmid : CtWalk step cost (insert m U) m m b := by
        change b ∈ M at hb
        induction hb using AddSubmonoid.closure_induction with
        | mem x hx => exact CtWalk.mono hx hu
        | zero => exact .nil _
        | add _ _ _ _ h g => exact .join hm h g
      exact CtWalk.join hm (.join hm (CtWalk.mono ha hu) hmid) (CtWalk.mono hc hu)

private theorem ctWalk_sl [Finite X] (step : Q → X → Q) (cost : Q → X → A)
    (U : Set Q) (hU : U.Finite) (q r : Q) :
    IsSemilinearSet {a | CtWalk step cost U q r a} := by
  classical
  induction U, hU using Set.Finite.induction_on generalizing q r with
  | empty =>
    apply IsSemilinearSet.of_finite
    apply ((Set.finite_range (cost q)).insert 0).subset
    intro a ha
    change CtWalk step cost ∅ q r a at ha
    cases ha with
    | nil => exact Set.mem_insert _ _
    | edge _ b => exact Or.inr ⟨b, rfl⟩
    | join h => exact False.elim h
  | @insert m U hm hU ih =>
    rw [ctWalk_step]
    exact (ih q r).union (((ih q m).add (ih m m).closure).add (ih m r))

private theorem ctWalk_extend {step : Q → X → Q} {cost : Q → X → A}
    {U : Set Q} {q r a} (h : CtWalk step cost U q r a)
    (R : Q → A → Prop)
    (hs : ∀ p x b, R p x → R (step p b) (x + cost p b)) (x : A) (hx : R q x) :
    R r (x + a) := by
  induction h generalizing x with
  | nil => simpa using hx
  | edge => exact hs _ _ _ hx
  | join _ _ _ ih ig =>
    rw [← add_assoc]
    exact ig _ (ih _ hx)

end

omit [Fintype B] [DecidableEq B] in
private theorem ct_in_snoc (T : Finset B) (u : List B) (b : B) :
    InLetters T (u ++ [b]) ↔ InLetters T u ∧ b ∈ T := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left _ ha), h b (by simp)⟩
  · rintro ⟨hu, hb⟩ a ha
    rcases List.mem_append.mp ha with h | h
    · exact hu a h
    · simpa [List.mem_singleton.mp h] using hb

omit [Fintype B] [DecidableEq B] in
private theorem ct_par (cs : CoxeterSystem M W) (T : Finset B) (u : List B)
    (hu : InLetters T u) : cs.wordProd u ∈ Par cs T := by
  induction u with
  | nil => rw [CoxeterSystem.wordProd_nil]; exact (Par cs T).one_mem
  | cons b u ih =>
    rw [CoxeterSystem.wordProd_cons]
    exact (Par cs T).mul_mem (Subgroup.subset_closure ⟨b, hu b (by simp), rfl⟩)
      (ih (fun a h => hu a (List.mem_cons_of_mem _ h)))

open scoped Pointwise in
set_option maxHeartbeats 1200000 in
omit [Fintype B] [DecidableEq B] in
private theorem ct_lang {Q A : Type} [Finite Q] [AddCommMonoid A]
    (T : Finset B) (step : Q → B → Q) (cost : Q → B → A)
    (state : List B → Q) (wt : List B → A)
    (hs : ∀ u, InLetters T u → ∀ b ∈ T, state (u ++ [b]) = step (state u) b)
    (hw : ∀ u, InLetters T u → ∀ b ∈ T, wt (u ++ [b]) = wt u + cost (state u) b)
    (accept : Set Q) (last : Q → A) :
    IsSemilinearSet {x | ∃ u, InLetters T u ∧ state u ∈ accept ∧
      wt u + last (state u) = x} := by
  let go (q : Q) (b : T) := step q b
  let pay (q : Q) (b : T) := cost q b
  let R (q : Q) (x : A) := ∃ u, InLetters T u ∧ state u = q ∧ wt u = x
  have hstep (p : Q) (x : A) (b : T) (h : R p x) :
      R (go p b) (x + pay p b) := by
    obtain ⟨u, hu, rfl, rfl⟩ := h
    exact ⟨u ++ [b.val], (ct_in_snoc _ _ _).mpr ⟨hu, b.property⟩,
      hs u hu _ b.property, hw u hu _ b.property⟩
  let walks (q : Q) := {a | CtWalk go pay Set.univ (state []) q a}
  have hwalk (u : List B) (hu : InLetters T u) :
      ∃ a ∈ walks (state u), wt [] + a = wt u := by
    induction u using List.reverseRecOn with
    | nil => exact ⟨0, CtWalk.nil _, add_zero _⟩
    | append_singleton u b ih =>
      obtain ⟨hu, hb⟩ := (ct_in_snoc _ _ _).mp hu
      obtain ⟨a, ha, he⟩ := ih hu
      rw [hs u hu b hb, hw u hu b hb]
      have edge : CtWalk go pay Set.univ (state u) (step (state u) b) (cost (state u) b) :=
        CtWalk.edge (step := go) (cost := pay) (state u) (⟨b, hb⟩ : T)
      exact ⟨a + cost (state u) b, CtWalk.join (Set.mem_univ _) ha edge, by
        rw [← add_assoc, he]⟩
  have he :
      {x | ∃ u, InLetters T u ∧ state u ∈ accept ∧ wt u + last (state u) = x} =
      ⋃ q : accept, ({wt []} + walks q.val + {last q.val}) := by
    ext x
    constructor
    · rintro ⟨u, hu, hq, rfl⟩
      obtain ⟨a, ha, he⟩ := hwalk u hu
      exact Set.mem_iUnion.mpr ⟨⟨_, hq⟩, _, ⟨_, rfl, a, ha, he⟩, _, rfl, rfl⟩
    · intro hx
      obtain ⟨q, _, ⟨_, rfl, a, ha, rfl⟩, _, rfl, rfl⟩ := Set.mem_iUnion.mp hx
      obtain ⟨u, hu, hq, he⟩ := ctWalk_extend ha R hstep (wt [])
        ⟨[], by simp [InLetters], rfl, rfl⟩
      exact ⟨u, hu, hq.symm ▸ q.property, by rw [he, hq]⟩
  rw [he]
  exact IsSemilinearSet.iUnion (fun q => ((IsSemilinearSet.singleton _).add
    (ctWalk_sl go pay _ Set.finite_univ (state []) q.val)).add
    (IsSemilinearSet.singleton _))

section
variable {cs : CoxeterSystem M W} {I T : Finset B} (C : Chart cs I T)

-- Include the finite index as an integer coordinate so steps add vectors.
private abbrev CtX := ℤ × (Fin C.dim → ℤ)

private def ctIdx (x : W) : Fin C.n := (C.code x).1

private def ctPoint (x : W) : CtX C := (((ctIdx C x).val : ℤ), (C.code x).2)

private def ctDelta (i : Fin C.n) (b : B) : CtX C :=
  (((C.next i b).val : ℤ) - i.val, C.delta i b)

omit [Fintype B] in
private theorem ctPoint_inj : Set.InjOn (ctPoint C) (Par cs T : Set W) := by
  intro x hx y hy e
  apply C.injective hx hy
  apply Prod.ext
  · apply Fin.ext
    have h : ((ctIdx C x).val : ℤ) = (ctIdx C y).val := congrArg Prod.fst e
    exact_mod_cast h
  · have e₂ := congrArg Prod.snd e
    exact e₂

omit [Fintype B] in
private theorem ctPoint_step (x : W) (hx : x ∈ Par cs T) (b : B) (hb : b ∈ T) :
    ctIdx C (x * cs.simple b) = C.next (ctIdx C x) b ∧
    ctPoint C (x * cs.simple b) = ctPoint C x + ctDelta C (ctIdx C x) b := by
  simp [ctPoint, ctIdx, ctDelta, C.change x hx b hb]

omit [Fintype B] in
private theorem ctPoint_end (r : W) (hr : r ∈ Par cs T) :
    ∃ delta : Fin C.n → CtX C, ∀ x ∈ Par cs T,
      ctPoint C (x * r) = ctPoint C x + delta (ctIdx C x) := by
  obtain ⟨u, hu, he, hcost⟩ := C.inside r hr
  rw [← he]
  clear hcost he hr
  induction u with
  | nil => exact ⟨fun _ => 0, fun x _ => by simp [CoxeterSystem.wordProd_nil]⟩
  | cons b u ih =>
    obtain ⟨delta, hdelta⟩ := ih (fun a ha => hu a (List.mem_cons_of_mem _ ha))
    have hb := hu b (by simp)
    refine ⟨fun i => ctDelta C i b + delta (C.next i b), ?_⟩
    intro x hx
    have hx' : x * cs.simple b ∈ Par cs T := (Par cs T).mul_mem hx
      (Subgroup.subset_closure ⟨b, hb, rfl⟩)
    rw [CoxeterSystem.wordProd_cons, ← mul_assoc, hdelta _ hx',
      (ctPoint_step C x hx b hb).1, (ctPoint_step C x hx b hb).2, add_assoc]

omit [Fintype B] [DecidableEq B] in
private theorem ctWord_snoc (u : List B) (b : B) :
    cs.wordProd (u ++ [b]) = cs.wordProd u * cs.simple b := by
  simp [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil]

set_option maxHeartbeats 1200000 in
omit [Fintype B] in
private theorem ctPairs (l r : W) (hl : l ∈ Par cs T) (hr : r ∈ Par cs T) :
    IsSemilinearSet {p : CtX C × CtX C | ∃ x ∈ Par cs T, ctPoint C x = p.1 ∧
      ctPoint C (l * x * r) = p.2} := by
  obtain ⟨delta, hd⟩ := ctPoint_end C r hr
  let state (u : List B) := (ctIdx C (cs.wordProd u), ctIdx C (l * cs.wordProd u))
  let wt (u : List B) := (ctPoint C (cs.wordProd u), ctPoint C (l * cs.wordProd u))
  let step (q : Fin C.n × Fin C.n) (b : B) := (C.next q.1 b, C.next q.2 b)
  let pay (q : Fin C.n × Fin C.n) (b : B) := (ctDelta C q.1 b, ctDelta C q.2 b)
  let last (q : Fin C.n × Fin C.n) : CtX C × CtX C := (0, delta q.2)
  have ha (u : List B) (hu : InLetters T u) (b : B) (hb : b ∈ T) :
      state (u ++ [b]) = step (state u) b ∧ wt (u ++ [b]) = wt u + pay (state u) b := by
    have hx := ct_par cs T u hu
    have h₁ := ctPoint_step C _ hx b hb
    have h₂ := ctPoint_step C _ ((Par cs T).mul_mem hl hx) b hb
    dsimp only [state, wt, step, pay]
    rw [ctWord_snoc, ← mul_assoc]
    exact ⟨Prod.ext h₁.1 h₂.1, Prod.ext h₁.2 h₂.2⟩
  have he (u : List B) (hu : InLetters T u) :
      wt u + last (state u) = (ctPoint C (cs.wordProd u), ctPoint C (l * cs.wordProd u * r)) := by
    rw [hd _ ((Par cs T).mul_mem hl (ct_par cs T u hu))]
    exact Prod.ext (add_zero _) rfl
  convert ct_lang T step pay state wt (fun u hu b hb => (ha u hu b hb).1)
    (fun u hu b hb => (ha u hu b hb).2) Set.univ last using 1
  ext p
  constructor
  · rintro ⟨x, hx, h₁, h₂⟩
    obtain ⟨u, hu, h, _⟩ := C.inside x hx
    exact ⟨u, hu, Set.mem_univ _, by rw [he u hu, h, h₁, h₂]⟩
  · rintro ⟨u, hu, _, h⟩
    rw [he u hu] at h
    exact ⟨_, ct_par cs T u hu, congrArg Prod.fst h, congrArg Prod.snd h⟩

omit [Fintype B] in
private theorem ctWord_cost :
    IsSemilinearSet {p : CtX C × ℕ | ∃ u, InLetters T u ∧
      ctPoint C (cs.wordProd u) = p.1 ∧ (u.filter (fun b => b ∈ I)).length = p.2} := by
  let state (u : List B) := ctIdx C (cs.wordProd u)
  let wt (u : List B) := (ctPoint C (cs.wordProd u), (u.filter (fun b => b ∈ I)).length)
  let pay (q : Fin C.n) (b : B) := (ctDelta C q b, (if b ∈ I then 1 else 0 : ℕ))
  have ha (u : List B) (hu : InLetters T u) (b : B) (hb : b ∈ T) :
      state (u ++ [b]) = C.next (state u) b ∧ wt (u ++ [b]) = wt u + pay (state u) b := by
    have h := ctPoint_step C _ (ct_par cs T u hu) b hb
    dsimp only [state, wt, pay]
    rw [ctWord_snoc]
    refine ⟨h.1, Prod.ext h.2 ?_⟩
    by_cases hi : b ∈ I <;> simp [hi]
  convert ct_lang T C.next pay state wt (fun u hu b hb => (ha u hu b hb).1)
    (fun u hu b hb => (ha u hu b hb).2) Set.univ (fun _ => 0) using 1
  ext p
  simp [wt, Prod.ext_iff]

private theorem ctRegular (L : Set (List B)) (hL : RegularWords L) (U : Finset B) :
    IsSemilinearSet {x | ∃ u ∈ L, InLetters T u ∧ u.toFinset = U ∧
      ctPoint C (cs.wordProd u) = x} := by
  obtain ⟨n, go, s, F, h⟩ := hL
  let state (u : List B) := (ctIdx C (cs.wordProd u), u.foldl go s, u.toFinset)
  let wt (u : List B) := ctPoint C (cs.wordProd u)
  let step (q : Fin C.n × Fin n × Finset B) (b : B) :=
    (C.next q.1 b, go q.2.1 b, insert b q.2.2)
  let pay (q : Fin C.n × Fin n × Finset B) (b : B) := ctDelta C q.1 b
  let accept : Set (Fin C.n × Fin n × Finset B) := {q | q.2.1 ∈ F ∧ q.2.2 = U}
  have ha (u : List B) (hu : InLetters T u) (b : B) (hb : b ∈ T) :
      state (u ++ [b]) = step (state u) b ∧ wt (u ++ [b]) = wt u + pay (state u) b := by
    have hi := ctPoint_step C _ (ct_par cs T u hu) b hb
    dsimp only [state, step, wt, pay]
    rw [ctWord_snoc]
    refine ⟨Prod.ext hi.1 (Prod.ext ?_ ?_), hi.2⟩
    · simp
    · ext
      simp
  convert ct_lang T step pay state wt (fun u hu b hb => (ha u hu b hb).1)
    (fun u hu b hb => (ha u hu b hb).2) accept (fun _ => 0) using 1
  ext x
  simp only [Set.mem_ofPred_eq, state, accept, wt, add_zero, h]
  exact exists_congr fun _ => by tauto

end

section
variable {A : Type} [AddCommMonoid A] [AddMonoid.FG A]

private theorem ctSL_true (p : Prop) : IsSemilinearSet {_x : A | p} := by
  classical
  by_cases h : p <;> simp [h]

omit [AddMonoid.FG A] in
private theorem ctSL_ex {J : Type} [Finite J] (R : J → A → Prop)
    (h : ∀ j, IsSemilinearSet {a | R j a}) : IsSemilinearSet {a | ∃ j, R j a} := by
  rw [show {a | ∃ j, R j a} = ⋃ j, {a | R j a} by ext; simp]
  exact IsSemilinearSet.iUnion h

private theorem ctSL_all {J : Type} [Finite J] (R : J → A → Prop)
    (h : ∀ j, IsSemilinearSet {a | R j a}) : IsSemilinearSet {a | ∀ j, R j a} := by
  have g := (ctSL_ex (fun j a => ¬ R j a) (fun j => (h j).compl)).compl
  convert g using 1
  ext a
  simp

private theorem ctSL_fst (S : Set A) (hs : IsSemilinearSet S) :
    IsSemilinearSet {p : A × ℕ | p.1 ∈ S} :=
  hs.preimage (AddMonoidHom.fst A ℕ)

private theorem ctSL_rel (S : Set (A × A)) (R : Set (A × ℕ)) (hs : IsSemilinearSet S)
    (hr : IsSemilinearSet R) :
    IsSemilinearSet {p : A × ℕ | ∃ y, (p.1, y) ∈ S ∧ (y, p.2) ∈ R} := by
  let g : A × A × ℕ →+ A × A :=
    { toFun := fun x => (x.1, x.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
  let f : A × A × ℕ →+ A × ℕ :=
    { toFun := fun x => (x.1, x.2.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
  convert ((hs.preimage g).inter (hr.preimage (AddMonoidHom.snd A (A × ℕ)))).image f using 1
  ext p
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨(p.1, y, p.2), ⟨hy, h⟩, rfl⟩
  · rintro ⟨⟨x, y, n⟩, ⟨hy, h⟩, rfl⟩
    exact ⟨y, hy, h⟩

open scoped Pointwise in
set_option maxHeartbeats 1200000 in
private theorem ctSL_budget (R : Set (A × ℕ)) (hr : IsSemilinearSet R) (l r : ℕ) :
    IsSemilinearSet {p : A × ℕ | ∃ n, (p.1, n) ∈ R ∧ l + n ≤ p.2 + r} := by
  let i : ℕ →+ A × ℕ :=
    { toFun := fun k => (0, k)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext (zero_add (0 : A)).symm rfl }
  let f : (A × ℕ) × ℕ →+ A × ℕ := AddMonoidHom.fst _ _
  let g : (A × ℕ) × ℕ →+ ℕ := AddMonoidHom.snd _ _
  let h : (A × ℕ) × ℕ →+ A × ℕ := f + i.comp g
  have hi : IsSemilinearSet (Set.univ : Set ℕ) := IsSemilinearSet.univ
  have hu := (hr.add (IsSemilinearSet.singleton (i l))).add (hi.image i)
  have hv := ((hu.preimage h).inter ((IsSemilinearSet.singleton r).preimage g)).image f
  convert hv using 1
  ext p
  constructor
  · rintro ⟨n, hn, hk⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨(p, r), ⟨⟨_, ⟨(p.1, n), hn, i l, rfl, rfl⟩, i k,
      ⟨k, Set.mem_univ _, rfl⟩, ?_⟩, rfl⟩, rfl⟩
    change (p.1, n) + (0, l) + (0, k) = p + (0, r)
    exact Prod.ext (by simp) (show n + l + k = p.2 + r by omega)
  · rintro ⟨⟨⟨x, k⟩, z⟩, ⟨⟨_, ⟨⟨y, n⟩, hn, _, he, rfl⟩, _, ⟨a, _, rfl⟩, eq⟩, hz⟩, rfl⟩
    change z = r at hz
    subst z
    simp only [Set.mem_singleton_iff] at he
    rw [he] at eq
    change (y, n) + (0, l) + (0, a) = (x, k) + (0, r) at eq
    have e₁ : y = x := by simpa using congrArg Prod.fst eq
    have e₂ : n + l + a = k + r := congrArg Prod.snd eq
    subst y
    exact ⟨n, hn, show l + n ≤ k + r by omega⟩

end

section
variable {cs : CoxeterSystem M W} {I T : Finset B} (C : Chart cs I T)

-- A test is required to agree with its semilinear set only on chart codes.
private def CtTest (R : W → ℕ → Prop) : Prop :=
  ∃ S : Set (CtX C × ℕ), IsSemilinearSet S ∧
    ∀ x ∈ Par cs T, ∀ k, (ctPoint C x, k) ∈ S ↔ R x k

variable [AddMonoid.FG (CtX C)]

omit [Fintype B] in
private theorem ctTest_const (p : Prop) : CtTest C (fun _ _ => p) :=
  ⟨_, ctSL_true p, fun _ _ _ => Iff.rfl⟩

omit [Fintype B] in
private theorem ctTest_eq (y : W) : CtTest C (fun x _ => x = y) := by
  by_cases hy : y ∈ Par cs T
  · refine ⟨_, ctSL_fst _ (IsSemilinearSet.singleton (ctPoint C y)), ?_⟩
    intro x hx k
    exact ⟨fun h => ctPoint_inj C hx hy h, fun h => congrArg (ctPoint C) h⟩
  · refine ⟨∅, IsSemilinearSet.empty, ?_⟩
    intro x hx k
    exact ⟨fun h => False.elim h, fun h => False.elim (hy (h ▸ hx))⟩

variable {C}

omit [Fintype B] [AddMonoid.FG (CtX C)] in
private theorem CtTest.congr {R P : W → ℕ → Prop} (h : CtTest C R)
    (e : ∀ x ∈ Par cs T, ∀ k, R x k ↔ P x k) : CtTest C P := by
  obtain ⟨S, hs, he⟩ := h
  exact ⟨S, hs, fun x hx k => (he x hx k).trans (e x hx k)⟩

omit [Fintype B] in
private theorem CtTest.neg {R : W → ℕ → Prop} (h : CtTest C R) :
    CtTest C (fun x k => ¬ R x k) := by
  obtain ⟨S, hs, he⟩ := h
  exact ⟨Sᶜ, hs.compl, fun x hx k => not_congr (he x hx k)⟩

omit [Fintype B] [AddMonoid.FG (CtX C)] in
private theorem CtTest.and {R P : W → ℕ → Prop} (h : CtTest C R) (g : CtTest C P) :
    CtTest C (fun x k => R x k ∧ P x k) := by
  obtain ⟨S, hs, he⟩ := h
  obtain ⟨D, hd, hd'⟩ := g
  exact ⟨S ∩ D, hs.inter hd, fun x hx k => and_congr (he x hx k) (hd' x hx k)⟩

omit [Fintype B] [AddMonoid.FG (CtX C)] in
private theorem CtTest.or {R P : W → ℕ → Prop} (h : CtTest C R) (g : CtTest C P) :
    CtTest C (fun x k => R x k ∨ P x k) := by
  obtain ⟨S, hs, he⟩ := h
  obtain ⟨D, hd, hd'⟩ := g
  exact ⟨S ∪ D, hs.union hd, fun x hx k => or_congr (he x hx k) (hd' x hx k)⟩

omit [Fintype B] in
private theorem ctTest_ex {J : Type} [Finite J] (R : J → W → ℕ → Prop)
    (h : ∀ j, CtTest C (R j)) : CtTest C (fun x k => ∃ j, R j x k) := by
  choose S hs he using h
  refine ⟨_, ctSL_ex (fun j p => p ∈ S j) hs, ?_⟩
  exact fun x hx k => exists_congr (fun j => he j x hx k)

omit [Fintype B] in
private theorem ctTest_all {J : Type} [Finite J] (R : J → W → ℕ → Prop)
    (h : ∀ j, CtTest C (R j)) : CtTest C (fun x k => ∀ j, R j x k) := by
  choose S hs he using h
  refine ⟨_, ctSL_all (fun j p => p ∈ S j) hs, ?_⟩
  exact fun x hx k => forall_congr' (fun j => he j x hx k)

variable (C)

omit [Fintype B] in
private theorem ctTest_inside (a b : W) (ha : a ∈ Par cs T) (hb : b ∈ Par cs T)
    (l r : ℕ) :
    CtTest C (fun x k => l + mI cs I (a * x * b) ≤ k + r) := by
  refine ⟨_, ctSL_budget _ (ctSL_rel _ _ (ctPairs C a b ha hb) (ctWord_cost C)) l r, ?_⟩
  intro x hx k
  have hm := (Par cs T).mul_mem ((Par cs T).mul_mem ha hx) hb
  constructor
  · rintro ⟨n, ⟨y, ⟨z, hz, hz₁, hz₂⟩, ⟨u, hu, hu₁, hu₂⟩⟩, hn⟩
    have ez : z = x := ctPoint_inj C hz hx hz₁
    subst z
    have eu : cs.wordProd u = a * x * b :=
      ctPoint_inj C (ct_par cs T u hu) hm (hu₁.trans hz₂.symm)
    have h := cost_on_word cs I u
    change (u.filter (fun b => b ∈ I)).length = n at hu₂
    rw [eu, hu₂] at h
    exact (Nat.add_le_add_left h l).trans hn
  · intro h
    obtain ⟨u, hu, eu, hu₂⟩ := C.inside _ hm
    exact ⟨_, ⟨_, ⟨x, hx, rfl, rfl⟩, ⟨u, hu, congrArg (ctPoint C) eu, hu₂⟩⟩, h⟩

omit [Fintype B] in
private theorem ctTest_bound (l r : ℕ) : CtTest C (fun _ k => l ≤ k + r) := by
  have hs := ctSL_budget ({p : CtX C × ℕ | p.2 = 0})
    ((IsSemilinearSet.singleton (0 : ℕ)).preimage (AddMonoidHom.snd (CtX C) ℕ)) l r
  refine ⟨_, hs, ?_⟩
  intro x hx k
  simp

set_option maxHeartbeats 1200000 in
omit [Fintype B] in
private theorem ctTest_between (g h : W) (l r : ℕ) :
    CtTest C (fun x k => l + mI cs I (g⁻¹ * x * h) ≤ k + r) := by
  obtain ⟨E, D, hm, hmin⟩ := C.ends g h
  have ex := ctTest_ex (fun y : E => fun x k =>
      x = y.val ∧ l + mI cs I (g⁻¹ * y.val * h) ≤ k + r)
    (fun y => (ctTest_eq C _).and (ctTest_bound C _ _))
  have good := (ctTest_ex (fun y : E => fun x _ => x = y.val)
    (fun y => ctTest_eq C _)).neg
  have terms := ctTest_ex (fun z : D => fun x k =>
      l + z.val.2.2 + mI cs I (z.val.1 * x * z.val.2.1) ≤ k + r)
    (fun z => ctTest_inside C _ _ (hm z.val z.property).1 (hm z.val z.property).2 _ _)
  apply (ex.or (good.and terms)).congr
  intro x hx k
  constructor
  · rintro (⟨y, rfl, hy⟩ | ⟨he, z, hz⟩)
    · exact hy
    · have hxe : x ∉ E := fun h => he ⟨⟨x, h⟩, rfl⟩
      have hu : mI cs I (g⁻¹ * x * h) ≤ z.val.2.2 + mI cs I (z.val.1 * x * z.val.2.1) :=
        (hmin x hx hxe).2 ⟨z.val, z.property, rfl⟩
      exact (Nat.add_le_add_left hu l).trans (by simpa only [add_assoc] using hz)
  · intro hu
    by_cases he : x ∈ E
    · exact Or.inl ⟨⟨x, he⟩, rfl, hu⟩
    obtain ⟨z, hz, heq⟩ := (hmin x hx he).1
    refine Or.inr ⟨?_, ⟨z, hz⟩, ?_⟩
    · rintro ⟨y, rfl⟩
      exact he y.property
    · rw [← heq] at hu
      simpa only [add_assoc] using hu

omit [Fintype B] in
private theorem ctTest_move {J : Type} [Finite J] (d : J → W) (v w : J → ℕ) :
    CtTest C (fun x k => Move (mI cs I) d v w x k) := by
  have lower (h g : J) :
      CtTest C (fun x k => k + w h ≤ v g + mI cs I ((d g)⁻¹ * x * d h)) := by
    apply (ctTest_between C (d g) (d h) (v g + 1) (w h)).neg.congr
    intro x hx k
    omega
  refine (ctTest_const C (∃ h, w h = 0)).and (ctTest_all (fun h x k =>
    (∀ g, k + w h ≤ v g + mI cs I ((d g)⁻¹ * x * d h)) ∧
    ∃ g, k + w h = v g + mI cs I ((d g)⁻¹ * x * d h)) ?_)
  intro h
  refine (ctTest_all _ (lower h)).and (ctTest_ex _ ?_)
  intro g
  apply ((lower h g).and (ctTest_between C (d g) (d h) (v g) (w h))).congr
  intro x hx k
  exact le_antisymm_iff.symm

end

private theorem ctSeries_image {X A : Type} [AddCancelCommMonoid A] [AddMonoid.FG A]
    (R : X → ℕ → Prop) (f : X → A)
    (hfin : ∀ k, {x | R x k}.Finite) (hinj : ∀ k, Set.InjOn f {x | R x k})
    (S : Set (A × ℕ)) (hs : IsSemilinearSet S)
    (he : ∀ p : A × ℕ, p ∈ S ↔ ∃ x, R x p.2 ∧ f x = p.1) :
    Fraction (SeriesOf R) := by
  let d := AddMonoidHom.snd A ℕ
  let g (k : ℕ) (x : X) := (f x, k)
  have eq (k : ℕ) : {p | p ∈ S ∧ d p = k} = g k '' {x | R x k} := by
    ext p
    constructor
    · rintro ⟨hp, rfl⟩
      obtain ⟨x, hx, e⟩ := (he p).mp hp
      exact ⟨x, hx, Prod.ext e rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(he _).mpr ⟨x, hx, rfl⟩, rfl⟩
  have hf : ctFin d S := fun k => by
    rw [eq]
    exact (hfin k).image _
  have heq : ctSer d S = SeriesOf R := by
    ext k
    have hi : Set.InjOn (g k) {x | R x k} :=
      fun _ hx _ hy h => hinj k hx hy (congrArg Prod.fst h)
    simp only [ctSer, SeriesOf, PowerSeries.coeff_mk, eq, Set.InjOn.ncard_image hi]
  rw [← heq]
  exact ctSL_fraction d hs hf

private theorem ctChart_count {J : Type} [Finite J] (cs : CoxeterSystem M W)
    (I : Finset B) (hm : CostLaw (mI cs I)) (d : J → W) (v w : J → ℕ)
    (L : Set (List B)) (hL : LocalWords cs I L) (U T : Finset B) (C : Chart cs I T)
    (hu : U ⊆ T) :
    Fraction (SeriesOf (fun u k =>
      (u ∈ L ∧ Move (mI cs I) d v w (cs.wordProd u) k) ∧ u.toFinset = U)) := by
  have valid (u : List B) (he : u.toFinset = U) : InLetters T u := by
    intro b hb
    apply hu
    rw [← he]
    exact List.mem_toFinset.mpr hb
  obtain ⟨D, hd, he⟩ := ctTest_move C d v w
  have h := (ctSL_fst _ (ctRegular C L hL.1 U)).inter hd
  refine ctSeries_image _ (fun u => ctPoint C (cs.wordProd u))
    (fun k => (ct_move_finite cs I hm d v w L hL.2.1 k).subset (fun _ hu => hu.1))
    ?_ _ h ?_
  · intro k u hx z hz e
    exact hL.2.1 hx.1.1 hz.1.1 (ctPoint_inj C (ct_par cs T u (valid u hx.2))
      (ct_par cs T z (valid z hz.2)) e)
  · rintro ⟨x, k⟩
    constructor
    · rintro ⟨⟨u, hl, ht, heq, hx⟩, hm'⟩
      change ctPoint C (cs.wordProd u) = x at hx
      subst x
      exact ⟨u, ⟨⟨hl, (he _ (ct_par cs T u ht) k).mp hm'⟩, heq⟩, rfl⟩
    · rintro ⟨u, ⟨⟨hl, hm'⟩, heq⟩, hx⟩
      change ctPoint C (cs.wordProd u) = x at hx
      subst x
      have ht := valid u heq
      exact ⟨⟨u, hl, ht, heq, rfl⟩, (he _ (ct_par cs T u ht) k).mpr hm'⟩

private theorem ctOnce {X : Type} (R : X → ℕ → Prop)
    (hu : ∀ x k y j, R x k → R y j → x = y ∧ k = j) :
    Fraction (SeriesOf R) := by
  by_cases h : ∃ x k, R x k
  · obtain ⟨x, k, hx⟩ := h
    refine ⟨Polynomial.X ^ k, 1, one_ne_zero, ?_⟩
    rw [Polynomial.coe_one, one_mul]
    ext j
    have he : {y | R y j} = {y | x = y ∧ k = j} := by
      ext y
      exact ⟨hu x k y j hx, fun e => by
        obtain ⟨e₁, e₂⟩ := e
        rw [← e₁, ← e₂]
        exact hx⟩
    simp only [SeriesOf, PowerSeries.coeff_mk, he, Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow]
    by_cases hkj : k = j
    · subst j
      have hx' : {y | x = y ∧ k = k} = {x} := by ext y; simp [eq_comm]
      rw [hx']
      simp
    · simp [hkj, Ne.symm hkj]
  · push Not at h
    have hz : SeriesOf R = 0 := by
      ext
      simp [SeriesOf, h]
    rw [hz]
    exact ct_zero


theorem count_transition {J : Type} [Finite J] (cs : CoxeterSystem M W) (I : Finset B)
    (hm : CostLaw (mI cs I)) (d : J → W) (v w : J → ℕ)
    (L : Set (List B)) (hL : LocalWords cs I L) :
    CountableByFraction (fun t b => t ∈ L ∧ Move (mI cs I) d v w (cs.wordProd t) b) := by
  classical
  have hf := ct_move_finite cs I hm d v w L hL.2.1
  refine ⟨hf, ct_partition _ List.toFinset hf ?_⟩
  -- One chart per exact support suffices, even if several charts cover it.
  intro U
  by_cases h : ∃ T, Nonempty (Chart cs I T) ∧ U ⊆ T
  · obtain ⟨T, ⟨C⟩, hu⟩ := h
    exact ctChart_count cs I hm d v w L hL U T C hu
  have short (u : List B) (hl : u ∈ L) (he : u.toFinset = U) : u.length = 1 := by
    rcases hL.2.2 u hl with hu | ⟨T, hc, ht⟩
    · exact hu
    · apply False.elim
      apply h
      refine ⟨T, hc, ?_⟩
      rw [← he]
      exact fun b hb => ht b (List.mem_toFinset.mp hb)
  apply ctOnce
  rintro u k z j ⟨⟨hl, hk⟩, he⟩ ⟨⟨hl', hj⟩, he'⟩
  have e : u = z := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (short u hl he)
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (short z hl' he')
    simpa using he.trans he'.symm
  subst z
  exact ⟨rfl, (move_unique hk hj).2⟩

end Coxeter

section PathAlgebra

private theorem cp_poly (p : Polynomial ℚ) : Fraction (p : PowerSeries ℚ) :=
  ⟨p, 1, one_ne_zero, by simp⟩

private theorem cp_zero : Fraction 0 := by
  simpa using cp_poly 0

private theorem cp_one : Fraction 1 := by
  simpa using cp_poly 1

private theorem cp_add {a b : PowerSeries ℚ} (ha : Fraction a) (hb : Fraction b) :
    Fraction (a + b) := by
  obtain ⟨p, q, hq, hp⟩ := ha
  obtain ⟨r, s, hs, hr⟩ := hb
  refine ⟨s * p + q * r, q * s, mul_ne_zero hq hs, ?_⟩
  rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
    ← hp, ← hr]
  ring

private theorem cp_sub {a b : PowerSeries ℚ} (ha : Fraction a) (hb : Fraction b) :
    Fraction (a - b) := by
  obtain ⟨p, q, hq, hp⟩ := ha
  obtain ⟨r, s, hs, hr⟩ := hb
  refine ⟨s * p - q * r, q * s, mul_ne_zero hq hs, ?_⟩
  rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
    ← hp, ← hr]
  ring

private theorem cp_mul {a b : PowerSeries ℚ} (ha : Fraction a) (hb : Fraction b) :
    Fraction (a * b) := by
  obtain ⟨p, q, hq, hp⟩ := ha
  obtain ⟨r, s, hs, hr⟩ := hb
  refine ⟨p * r, q * s, mul_ne_zero hq hs, ?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hp, ← hr]
  ring

private theorem cp_cancel {d x : PowerSeries ℚ} (hd : Fraction d) (hne : d ≠ 0)
    (hx : Fraction (d * x)) : Fraction x := by
  obtain ⟨p, q, hq, hp⟩ := hd
  obtain ⟨r, s, hs, hr⟩ := hx
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, Polynomial.coe_zero] at hp
    have hq' : (q : PowerSeries ℚ) ≠ 0 := by
      intro heq
      apply hq
      apply Polynomial.coe_injective
      simpa using heq
    exact (mul_ne_zero hq' hne) hp
  refine ⟨q * r, s * p, mul_ne_zero hs hp0, ?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hp, ← hr]
  ring

private theorem cp_sum {ι : Type} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, Fraction (f i)) : Fraction (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cp_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact cp_add (hf i (by simp)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/- Eliminate a state without division in the power series ring. The zero-degree
   part of the transition graph stays inside the same strict relation.
   A common scalar d on the left has constant coefficient one throughout. -/
private theorem cp_linear {ι : Type} (R : ι → ι → Prop)
    (irr : ∀ i, ¬ R i i) (tr : ∀ i j k, R i j → R j k → R i k)
    (x : ι → PowerSeries ℚ) (s : Finset ι) (d : PowerSeries ℚ)
    (b : ι → PowerSeries ℚ) (c : ι → ι → PowerSeries ℚ)
    (hd : Fraction d) (hd0 : PowerSeries.constantCoeff d = 1)
    (hb : ∀ i, Fraction (b i)) (hc : ∀ i j, Fraction (c i j))
    (hR : ∀ i j, PowerSeries.constantCoeff (c i j) ≠ 0 → R i j)
    (eqn : ∀ i ∈ s, d * x i = b i + ∑ j ∈ s, c i j * x j) :
    ∀ i ∈ s, Fraction (x i) := by
  classical
  induction s using Finset.induction_on generalizing d b c with
  | empty => simp
  | @insert p s hp ih =>
    let a := d - c p p
    have ha : Fraction a := cp_sub hd (hc p p)
    have hpp : PowerSeries.constantCoeff (c p p) = 0 := by
      by_contra h
      exact irr p (hR p p h)
    have ha0 : PowerSeries.constantCoeff a = 1 := by
      simp [a, hd0, hpp]
    have row (i) (hi : i ∈ insert p s) :
        d * x i = b i + (c i p * x p + ∑ j ∈ s, c i j * x j) := by
      rw [eqn i hi, Finset.sum_insert hp]
    have pivot : a * x p = b p + ∑ j ∈ s, c p j * x j := by
      rw [show a = d - c p p from rfl, sub_mul, row p (Finset.mem_insert_self _ _)]
      ring
    let b' (i : ι) := a * b i + c i p * b p
    let c' (i j : ι) := a * c i j + c i p * c p j
    have rel (i j : ι) (h : PowerSeries.constantCoeff (c' i j) ≠ 0) : R i j := by
      by_contra hn
      have hij : PowerSeries.constantCoeff (c i j) = 0 := by
        by_contra hne
        exact hn (hR i j hne)
      by_cases hip : PowerSeries.constantCoeff (c i p) = 0
      · simp [c', hij, hip] at h
      · have hpj : PowerSeries.constantCoeff (c p j) = 0 := by
          by_contra hne
          exact hn (tr i p j (hR i p hip) (hR p j hne))
        simp [c', hij, hpj] at h
    have rows (i : ι) (hi : i ∈ s) :
        a * d * x i = b' i + ∑ j ∈ s, c' i j * x j := by
      calc
        a * d * x i = a * b i + c i p * (a * x p) +
            a * (∑ j ∈ s, c i j * x j) := by
          rw [mul_assoc, row i (Finset.mem_insert_of_mem hi)]
          ring
        _ = b' i + ∑ j ∈ s, c' i j * x j := by
          rw [pivot]
          simp only [b', c', add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
            mul_assoc]
          ring
    have rest := ih (a * d) b' c' (cp_mul ha hd) (by rw [map_mul, ha0, hd0, one_mul])
      (fun i => cp_add (cp_mul ha (hb i)) (cp_mul (hc i p) (hb p)))
      (fun i j => cp_add (cp_mul ha (hc i j)) (cp_mul (hc i p) (hc p j))) rel rows
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · have hne : a ≠ 0 := by
        intro h
        simp [h] at ha0
      apply cp_cancel ha hne
      rw [pivot]
      exact cp_add (hb _) (cp_sum s _ fun j hj => cp_mul (hc _ j) (rest j hj))
    · exact rest i his

end PathAlgebra

section Paths

variable {X G : Type} (f : X → G) (P : Parser X) (A : Weights G)

private def cpPath (i : P.Q × A.S) (ts : List X) (k : ℕ) : Prop :=
  P.reads i.1 ts ∧ A.total i.2 (ts.map f) = k

private def cpToken (i j : P.Q × A.S) (t : X) (b : ℕ) : Prop :=
  t ∈ P.edge i.1 j.1 ∧ A.step i.2 (f t) = j.2 ∧ A.toll i.2 (f t) = b

/- A state is kept if it has an accepting suffix and only finitely many at
   each cost. This property suffices even for states unreachable from start. -/
private def cpGood (i : P.Q × A.S) : Prop :=
  (∀ k, {ts | cpPath f P A i ts k}.Finite) ∧ ∃ k ts, cpPath f P A i ts k

private abbrev cpStates := {i : P.Q × A.S // cpGood f P A i}

private theorem cp_cons {i j : P.Q × A.S} {t : X} {b k : ℕ} {ts : List X}
    (he : cpToken f P A i j t b) (ht : cpPath f P A j ts k) :
    cpPath f P A i (t :: ts) (b + k) := by
  refine ⟨⟨j.1, he.1, ht.1⟩, ?_⟩
  rw [List.map_cons, Weights.total, he.2.1, he.2.2, ht.2]

private theorem cp_tail {i : P.Q × A.S} {t : X} {k : ℕ} {ts : List X}
    (hi : cpGood f P A i) (h : cpPath f P A i (t :: ts) k) :
    ∃ (j : cpStates f P A) (b l : ℕ), b + l = k ∧
      cpToken f P A i j.val t b ∧ cpPath f P A j.val ts l := by
  obtain ⟨hr, hw⟩ := h
  rw [Parser.reads] at hr
  obtain ⟨q, hq, hts⟩ := hr
  let j := (q, A.step i.2 (f t))
  let b := A.toll i.2 (f t)
  let l := A.total j.2 (ts.map f)
  have he : cpToken f P A i j t b := ⟨hq, rfl, rfl⟩
  have ht : cpPath f P A j ts l := ⟨hts, rfl⟩
  have hj : cpGood f P A j := by
    refine ⟨fun n => ?_, l, ts, ht⟩
    apply (hi.1 (b + n)).of_injOn (f := List.cons t)
    · intro us hu
      exact cp_cons f P A he hu
    · intro us hu vs hv eq
      exact (List.cons.inj eq).2
  exact ⟨⟨j, hj⟩, b, l, hw, he, ht⟩

private theorem cp_unique {i : P.Q × A.S} {j j' : cpStates f P A}
    {t : X} {b b' : ℕ}
    (he : cpToken f P A i j.val t b) (he' : cpToken f P A i j'.val t b') :
    j = j' ∧ b = b' := by
  have hq : some j.val.1 = some j'.val.1 :=
    Eq.trans (Eq.symm (show P.step i.1 t = some j.val.1 from he.1)) he'.1
  exact ⟨Subtype.ext (Prod.ext (Option.some.inj hq) (he.2.1.symm.trans he'.2.1)),
    he.2.2.symm.trans he'.2.2⟩

/- Strict comparison uses lengths measured in tokens. It also handles a
   token whose value is the identity. -/
private def cpLonger (i j : cpStates f P A) : Prop :=
  ∀ k ts, cpPath f P A j.val ts k →
    ∃ us, cpPath f P A i.val us k ∧ ts.length < us.length

private theorem cp_irrefl (i : cpStates f P A) : ¬ cpLonger f P A i i := by
  intro h
  obtain ⟨k, ts, ht⟩ := i.property.2
  have hf : {us | cpPath f P A i.val us k}.Finite := i.property.1 k
  have mem (us : List X) : us ∈ hf.toFinset ↔ cpPath f P A i.val us k := by simp
  obtain ⟨us, hu, hmax⟩ := Finset.exists_max_image hf.toFinset List.length
    ⟨ts, (mem ts).mpr ht⟩
  obtain ⟨vs, hv, hlt⟩ := h k us ((mem us).mp hu)
  exact (Nat.not_lt_of_ge (hmax vs ((mem vs).mpr hv))) hlt

private theorem cp_trans (i j l : cpStates f P A)
    (hij : cpLonger f P A i j) (hjl : cpLonger f P A j l) :
    cpLonger f P A i l := by
  intro k ts ht
  obtain ⟨us, hu, htu⟩ := hjl k ts ht
  obtain ⟨vs, hv, huv⟩ := hij k us hu
  exact ⟨vs, hv, htu.trans huv⟩

private theorem cp_strict (i j : cpStates f P A)
    (h : PowerSeries.constantCoeff (SeriesOf (cpToken f P A i.val j.val)) ≠ 0) :
    cpLonger f P A i j := by
  have hex : ∃ t, cpToken f P A i.val j.val t 0 := by
    by_contra hn
    have he : {t | cpToken f P A i.val j.val t 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun t ht => hn ⟨t, ht⟩)
    apply h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, SeriesOf, PowerSeries.coeff_mk, he]
    simp
  obtain ⟨t, ht⟩ := hex
  intro k ts hts
  refine ⟨t :: ts, ?_, by simp⟩
  simpa only [zero_add] using cp_cons f P A ht hts

private theorem cp_partition {ι Y : Type} (s : Finset ι) (U : ι → Set Y)
    (hf : ∀ i, (U i).Finite)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ y ∈ U i, y ∈ U j → i = j) :
    {y | ∃ i ∈ s, y ∈ U i}.Finite ∧
      {y | ∃ i ∈ s, y ∈ U i}.ncard = ∑ i ∈ s, (U i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hfin, hcard⟩ := ih fun j hj l hl =>
      hu j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl)
    have hd : Disjoint (U i) {y | ∃ j ∈ s, y ∈ U j} := by
      rw [Set.disjoint_left]
      rintro y hy ⟨j, hj, hyj⟩
      have he := hu i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) y hy hyj
      exact hi (he.symm ▸ hj)
    have heq : {y | ∃ j ∈ insert i s, y ∈ U j} =
        U i ∪ {y | ∃ j ∈ s, y ∈ U j} := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨j, rfl | hj, hy⟩
        · exact Or.inl hy
        · exact Or.inr ⟨j, hj, hy⟩
      · rintro (hy | ⟨j, hj, hy⟩)
        · exact ⟨i, Or.inl rfl, hy⟩
        · exact ⟨j, Or.inr hj, hy⟩
    rw [heq, Set.ncard_union_eq hd (hf i) hfin, hcard, Finset.sum_insert hi]
    exact ⟨(hf i).union hfin, rfl⟩

private def cpBlock (i : cpStates f P A) (z : cpStates f P A × ℕ × ℕ) : Set (List X) :=
  (fun v : X × List X => v.1 :: v.2) ''
    ({t | cpToken f P A i.val z.1.val t z.2.1} ×ˢ
     {ts | cpPath f P A z.1.val ts z.2.2})

private theorem cp_card_block (i : cpStates f P A) (z : cpStates f P A × ℕ × ℕ) :
    (cpBlock f P A i z).ncard =
      {t | cpToken f P A i.val z.1.val t z.2.1}.ncard *
      {ts | cpPath f P A z.1.val ts z.2.2}.ncard := by
  unfold cpBlock
  rw [Set.InjOn.ncard_image, Set.ncard_prod]
  intro v hv w hw h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

private theorem cp_count [Fintype (cpStates f P A)] (i : cpStates f P A) (k : ℕ)
    (hf : ∀ (j : cpStates f P A) b, {t | cpToken f P A i.val j.val t b}.Finite) :
    {ts | cpPath f P A i.val ts k}.ncard =
      {ts | ts = [] ∧ cpPath f P A i.val ts k}.ncard +
      ∑ j : cpStates f P A, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal k,
        {t | cpToken f P A i.val j.val t z.1}.ncard *
        {ts | cpPath f P A j.val ts z.2}.ncard := by
  classical
  have diag (z : ℕ × ℕ) :
      z ∈ Finset.HasAntidiagonal.antidiagonal k ↔ z.1 + z.2 = k := by
    cases z
    simp
  let s := (Finset.univ : Finset (cpStates f P A)) ×ˢ
    Finset.HasAntidiagonal.antidiagonal k
  let E := {ts | ts = [] ∧ cpPath f P A i.val ts k}
  let U := cpBlock f P A i
  let C := {ts | ∃ z ∈ s, ts ∈ U z}
  have hfU (z : cpStates f P A × ℕ × ℕ) : (U z).Finite :=
    ((hf z.1 z.2.1).prod (z.1.property.1 z.2.2)).image (fun v : X × List X => v.1 :: v.2)
  have hu : ∀ z ∈ s, ∀ w ∈ s, ∀ ts ∈ U z, ts ∈ U w → z = w := by
    rintro ⟨j, b, l⟩ hz ⟨j', b', l'⟩ hw _ ⟨⟨t, ts⟩, ⟨ht, hts⟩, rfl⟩
      ⟨⟨u, us⟩, ⟨hv, hus⟩, he⟩
    change u :: us = t :: ts at he
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    have same : j = j' ∧ b = b' :=
      cp_unique f P A (j := j) (j' := j') (b := b) (b' := b') ht hv
    have h₁ : b + l = k := (diag (b, l)).mp (Finset.mem_product.mp hz).2
    have h₂ : b' + l' = k := (diag (b', l')).mp (Finset.mem_product.mp hw).2
    rw [← same.2] at h₂
    exact Prod.ext same.1 (Prod.ext same.2 (Nat.add_left_cancel (h₁.trans h₂.symm)))
  obtain ⟨hc, hn⟩ := cp_partition s U hfU hu
  have hE : E.Finite :=
    (Set.finite_singleton ([] : List X)).subset fun _ h => h.1
  have hd : Disjoint E C := by
    rw [Set.disjoint_left]
    rintro _ ⟨rfl, _⟩ ⟨z, hz, ⟨t, ts⟩, _, he⟩
    cases he
  have eq : {ts | cpPath f P A i.val ts k} = E ∪ C := by
    ext ts
    constructor
    · intro h
      cases ts with
      | nil => exact Or.inl ⟨rfl, h⟩
      | cons t ts =>
        change cpPath f P A i.val (t :: ts) k at h
        obtain ⟨j, b, l, he, ht, hts⟩ := cp_tail f P A i.property h
        exact Or.inr ⟨(j, b, l), Finset.mem_product.mpr
          ⟨Finset.mem_univ _, (diag (b, l)).mpr he⟩, (t, ts), ⟨ht, hts⟩, rfl⟩
    · rintro (h | ⟨⟨j, b, l⟩, hz, ⟨t, ts⟩, ⟨ht, hts⟩, rfl⟩)
      · exact h.2
      · have he : b + l = k := (diag (b, l)).mp (Finset.mem_product.mp hz).2
        change cpPath f P A i.val (t :: ts) k
        rw [← he]
        exact cp_cons f P A ht hts
  rw [eq, Set.ncard_union_eq hd hE hc]
  change E.ncard + {ts | ∃ z ∈ s, ts ∈ U z}.ncard = _
  rw [hn]
  simp only [s, Finset.sum_product, U, cp_card_block, E]

private noncomputable def cpEnd (i : cpStates f P A) : PowerSeries ℚ := by
  classical
  exact if i.val.1 ∈ P.accept then PowerSeries.X ^ A.last i.val.2 else 0

private theorem cp_end_frac (i : cpStates f P A) : Fraction (cpEnd f P A i) := by
  classical
  unfold cpEnd
  split
  · simpa using cp_poly (Polynomial.X ^ A.last i.val.2)
  · exact cp_zero

private theorem cp_end_coeff (i : cpStates f P A) (k : ℕ) :
    PowerSeries.coeff k (cpEnd f P A i) =
      ({ts | ts = [] ∧ cpPath f P A i.val ts k}.ncard : ℚ) := by
  classical
  let E := {ts | ts = [] ∧ cpPath f P A i.val ts k}
  have he : E = if i.val.1 ∈ P.accept ∧ A.last i.val.2 = k then {[]} else ∅ := by
    split
    · rename_i ht
      ext ts
      cases ts <;> simp [E, cpPath, Parser.reads, Weights.total, ht.1, ht.2]
    · rename_i ht
      ext ts
      cases ts <;> simp [E, cpPath, Parser.reads, Weights.total, ht]
  change _ = (E.ncard : ℚ)
  rw [he]
  by_cases ha : i.val.1 ∈ P.accept
  · by_cases hk : A.last i.val.2 = k
    · simp [cpEnd, ha, hk, PowerSeries.coeff_X_pow]
    · simp [cpEnd, ha, hk, Ne.symm hk, PowerSeries.coeff_X_pow]
  · simp [cpEnd, ha]

private theorem cp_eqn [Fintype (cpStates f P A)] (i : cpStates f P A)
    (hf : ∀ (j : cpStates f P A) b, {t | cpToken f P A i.val j.val t b}.Finite) :
    1 * SeriesOf (cpPath f P A i.val) = cpEnd f P A i +
      ∑ j : cpStates f P A, SeriesOf (cpToken f P A i.val j.val) *
        SeriesOf (cpPath f P A j.val) := by
  rw [one_mul]
  apply PowerSeries.ext
  intro k
  rw [map_add, map_sum, cp_end_coeff]
  simp only [SeriesOf, PowerSeries.coeff_mk, PowerSeries.coeff_mul, cp_count f P A i k hf,
    Nat.cast_add, Nat.cast_sum, Nat.cast_mul]

private theorem cp_rational (i : cpStates f P A)
    (he : ∀ q r s u, CountableByFraction (fun t b =>
      t ∈ P.edge q r ∧ A.step s (f t) = u ∧ A.toll s (f t) = b)) :
    Fraction (SeriesOf (cpPath f P A i.val)) := by
  classical
  let hQ : Finite P.Q := P.finite
  let hS : Finite A.S := A.finite
  let fs := Fintype.ofFinite (cpStates f P A)
  have edges (j l : cpStates f P A) : CountableByFraction (cpToken f P A j.val l.val) :=
    he j.val.1 l.val.1 j.val.2 l.val.2
  exact cp_linear (cpLonger f P A) (cp_irrefl f P A) (cp_trans f P A)
    (fun j => SeriesOf (cpPath f P A j.val)) Finset.univ 1 (cpEnd f P A)
    (fun j l => SeriesOf (cpToken f P A j.val l.val)) cp_one (map_one _)
    (cp_end_frac f P A) (fun j l => (edges j l).2) (cp_strict f P A)
    (fun j _ => cp_eqn f P A j (fun l => (edges j l).1)) i (Finset.mem_univ i)

end Paths

theorem count_paths {X G : Type} [Group G] (f : X → G) (m : G → ℕ)
    (hm : CostLaw m) (P : Parser X) (A : Weights G) (hp : Represents P f)
    (ha : ∀ ts, P.reads P.start ts → A.total A.start (ts.map f) = m (Value f ts))
    (he : ∀ q r s u, CountableByFraction (fun t b =>
      t ∈ P.edge q r ∧ A.step s (f t) = u ∧ A.toll s (f t) = b)) :
    Fraction (SeriesOf (fun w k => m w = k)) := by
  let i := (P.start, A.start)
  have bij (k : ℕ) : Set.BijOn (Value f) {ts | cpPath f P A i ts k} {w | m w = k} := by
    refine ⟨?_, ?_, ?_⟩
    · intro ts ht
      exact (ha ts ht.1).symm.trans ht.2
    · intro ts ht us hu heq
      exact (hp (Value f us)).unique ⟨ht.1, heq⟩ ⟨hu.1, rfl⟩
    · intro w hw
      obtain ⟨ts, ⟨ht, hv⟩, _⟩ := hp w
      exact ⟨ts, ⟨ht, (ha ts ht).trans ((congrArg m hv).trans hw)⟩, hv⟩
  have hi : cpGood f P A i := by
    constructor
    · intro k
      have hf : {w | m w = k}.Finite := (hm.proper k).subset fun w hw => le_of_eq hw
      exact hf.of_injOn (bij k).mapsTo (bij k).injOn
    · obtain ⟨ts, ⟨ht, _⟩, _⟩ := hp 1
      exact ⟨_, ts, ht, rfl⟩
  have eq : SeriesOf (fun w k => m w = k) = SeriesOf (cpPath f P A i) := by
    apply PowerSeries.ext
    intro k
    rw [SeriesOf, SeriesOf, PowerSeries.coeff_mk, PowerSeries.coeff_mk, (bij k).ncard_eq]
  rw [eq]
  exact cp_rational f P A ⟨i, hi⟩ he

theorem main_proof :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] (M : CoxeterMatrix B)
      (cs : CoxeterSystem M W) (I : Finset B),
      ((Subgroup.closure (cs.simple '' {b | b ∉ I}) : Set W)).Finite →
      ∃ p q : Polynomial ℚ, q ≠ 0 ∧ (q : PowerSeries ℚ) * PI cs I = (p : PowerSeries ℚ) := by
  intro B W _ _ _ M cs I h
  have hm := concrete_cost cs I h
  obtain ⟨R⟩ := root_facts cs I h
  obtain ⟨H⟩ := chain_barriers cs I R
  obtain ⟨U⟩ := mark_and_visit cs I R H
  let finiteJ : Finite U.J := U.finite
  obtain ⟨A, v, hstep, htotal⟩ := cost_machine (mI cs I) U.d U.e hm U.base
  change Fraction (SeriesOf (fun w k => mI cs I w = k))
  apply count_paths cs.wordProd (mI cs I) hm U.P A U.reps
  · intro ts ht
    exact htotal _ (U.visit ts ht)
  · intro q r s u
    simp only [hstep]
    exact count_transition cs I hm U.d (v s) (v u) _ (U.localWords q r)

end OMA.S_mo_275895
theorem OMA.solution : type_of% @OMA.S_mo_275895.main := OMA.S_mo_275895.main_proof
