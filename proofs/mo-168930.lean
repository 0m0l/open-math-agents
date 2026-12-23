import OMAStatements.S_mo_168930

/-!
# The projective tensor square of c₀ does not embed in C(K) for countable compact K

Source: https://mathoverflow.net/questions/168930
Credit: @Cameron-Lyons

Work on the algebraic projective tensor product. Construct weighted
four-way trees of finite matrices. Each node adds a rank-one rectangle
between two disjoint halves, using a difference of indicators in each.
The height is the total weight along any branch.

* A tree of height h on singleton leaves has norm at least h/2. A dual
  witness at a node averages its four child witnesses and adds a product
  of two contrasts of child means. The parallelogram law pays for the
  new term out of the decrease in the squares of the means.
* For a fixed positive tolerance a bounded bilinear form has only
  boundedly many disjoint large row restrictions, and likewise for columns.
  Three disjoint witnesses can be turned into one larger witness by a
  majority identity. The bound is uniform over the point evaluations.
* Induct on closed subsets of K by Cantor–Bendixson derivatives. At each
  successor step build a sequence of disjoint trees with at most one
  large value per point. Graft them under a height-one outer tree which
  is small on the prescribed lower-rank closed set. At any point where
  this new layer is large it consumes at least one additional disjoint
  exceptional region outside the selected child.
* Thus the height can grow arbitrarily fast relative to the uniform
  bound on evaluations. After rescaling, a bounded inverse is impossible.

The real cube is used only for the majority calculation. Phases are
absorbed on the disjoint side and the lower bound uses scalar bilinear
forms throughout, so the proof also applies over the complex numbers.
-/

noncomputable section
namespace SquareObstruction

open Finset Filter Topology OMA.S_mo_168930
open scoped Classical TensorProduct ZeroAtInfty

variable {𝕜 : Type} [RCLike 𝕜]

/-! ## The algebraic tensor product and its coordinates -/

section

abbrev V (𝕜 : Type) [RCLike 𝕜] := C₀(ℕ, 𝕜)
abbrev W (𝕜 : Type) [RCLike 𝕜] := ⨂[𝕜] (_ : Fin 2), V 𝕜
abbrev Form (𝕜 : Type) [RCLike 𝕜] := W 𝕜 →ₗ[𝕜] 𝕜

def atom : V 𝕜 →ₗ[𝕜] V 𝕜 →ₗ[𝕜] W 𝕜 :=
  (MultilinearMap.ofSubsingletonₗ 𝕜 𝕜 (V 𝕜) (W 𝕜) (0 : Fin 1)).symm.toLinearMap.comp
    (PiTensorProduct.tprod 𝕜 (s := fun _ : Fin 2 => V 𝕜)).curryLeft

theorem atom_eq (m : Fin 2 → V 𝕜) :
    atom (m 0) (m 1) = PiTensorProduct.tprod 𝕜 m := by
  change PiTensorProduct.tprod 𝕜 (s := fun _ : Fin 2 => V 𝕜)
    (Fin.cons (m 0) (fun _ => m 1)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem norm_atom (x y : V 𝕜) : ‖atom x y‖ ≤ ‖x‖ * ‖y‖ := by
  change ‖atom (![x,y] 0) (![x,y] 1)‖ ≤ _
  rw [atom_eq]
  simpa [Fin.prod_univ_two] using PiTensorProduct.projectiveSeminorm_tprod_le ![x,y]

def pairForm (u v : V 𝕜 →ₗ[𝕜] 𝕜) : Form 𝕜 :=
  PiTensorProduct.lift (LinearMap.uncurryLeft (M := fun _ : Fin 2 => V 𝕜)
    ((MultilinearMap.ofSubsingletonₗ 𝕜 𝕜 (V 𝕜) 𝕜 (0 : Fin 1)).toLinearMap.comp (u.smulRight v)))

theorem pairForm_atom (u v : V 𝕜 →ₗ[𝕜] 𝕜) (x y : V 𝕜) :
    pairForm u v (atom x y) = u x * v y := by
  change pairForm u v (atom (![x,y] 0) (![x,y] 1)) = _
  rw [atom_eq, pairForm, PiTensorProduct.lift.tprod]
  rfl

theorem ev_bound (x : V 𝕜) (i : ℕ) : ‖x i‖ ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm x.toBCF i

theorem vn_bound {x : V 𝕜} (h : ∀ i, ‖x i‖ ≤ 1) : ‖x‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le_of_nonempty (f := x.toBCF)).mpr h

def mark (s : Finset ℕ) : V 𝕜 where
  toFun i := if i ∈ s then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    apply tendsto_const_nhds.congr'
    filter_upwards [s.finite_toSet.compl_mem_cofinite] with i hi
    exact (if_neg (show i ∉ s from hi)).symm

theorem mark_apply (s : Finset ℕ) (i : ℕ) :
    (mark s : V 𝕜) i = if i ∈ s then 1 else 0 := rfl

end

/-! ## The real cube and signed indicators -/

section

/-- One side of a rectangle is allowed complex phases. The other side
stays in the real cube for the three-term majority identity. -/
def Box (x : V 𝕜) : Prop := ∀ i, ∃ a : ℝ, |a| ≤ 1 ∧ x i = (a : 𝕜)

def On (x : V 𝕜) (s : Finset ℕ) : Prop := ∀ i ∉ s, x i = 0

theorem Box.le {x : V 𝕜} (hx : Box x) : ‖x‖ ≤ 1 := by
  apply vn_bound
  intro i
  obtain ⟨a,ha,e⟩ := hx i
  rwa [e, RCLike.norm_ofReal]

theorem Box.neg {x : V 𝕜} (hx : Box x) : Box (-x) := by
  intro i
  obtain ⟨a,ha,e⟩ := hx i
  exact ⟨-a, by rwa [abs_neg], by simp [e]⟩

theorem On.mono {x : V 𝕜} {s t : Finset ℕ} (h : On x s) (hst : s ⊆ t) : On x t :=
  fun i hi => h i (fun his => hi (hst his))

theorem On.neg {x : V 𝕜} {s : Finset ℕ} (h : On x s) : On (-x) s :=
  fun i hi => by simp [h i hi]

theorem On.add {x y : V 𝕜} {s t : Finset ℕ} (hx : On x s) (hy : On y t) :
    On (x+y) (s∪t) := by
  intro i hi
  simp only [mem_union, not_or] at hi
  simp [hx i hi.1, hy i hi.2]

theorem On.add_le {x y : V 𝕜} {s t : Finset ℕ} (hx : On x s) (hy : On y t)
    (hst : Disjoint s t) (hx' : ‖x‖ ≤ 1) (hy' : ‖y‖ ≤ 1) : ‖x+y‖ ≤ 1 := by
  apply vn_bound
  intro i
  by_cases hi : i ∈ s
  · simpa [hy i (disjoint_left.mp hst hi)] using (ev_bound x i).trans hx'
  · simpa [hx i hi] using (ev_bound y i).trans hy'

def contrast (s t : Finset ℕ) : V 𝕜 := mark s - mark t

theorem contrast_apply (s t : Finset ℕ) (i : ℕ) :
    (contrast s t : V 𝕜) i = (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0) := by
  simp [contrast, mark_apply]

theorem contrast_box (s t : Finset ℕ) : Box (contrast s t : V 𝕜) := by
  intro i
  refine ⟨(if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0), ?_, ?_⟩
  · split_ifs <;> norm_num
  · rw [contrast_apply]
    split_ifs <;> norm_num

theorem contrast_on (s t : Finset ℕ) : On (contrast s t : V 𝕜) (s∪t) := by
  intro i hi
  simp only [mem_union, not_or] at hi
  simp [contrast_apply, hi.1, hi.2]

theorem box_majority_bound {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) : |(a+b+c-a*b*c)/2| ≤ 1 := by
  rw [abs_le] at ha hb hc ⊢
  have h₁ := mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 1-b by linarith)
  have h₂ := mul_nonneg (show 0 ≤ 1+a by linarith) (show 0 ≤ 1+b by linarith)
  have h₃ := mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 1+b by linarith)
  have h₄ := mul_nonneg (show 0 ≤ 1+a by linarith) (show 0 ≤ 1-b by linarith)
  have hc₁ : 0 ≤ 1-c := by linarith
  have hc₂ : 0 ≤ 1+c := by linarith
  constructor
  · linarith [mul_nonneg h₃ hc₂, mul_nonneg h₄ hc₂, h₂]
  · linarith [mul_nonneg h₃ hc₁, mul_nonneg h₄ hc₁, h₁]

def majority (x y z : V 𝕜) : V 𝕜 := (2:𝕜)⁻¹ • (x + y + z - x*y*z)

theorem Box.majority_mem {x y z : V 𝕜} (hx : Box x) (hy : Box y) (hz : Box z) :
    Box (majority x y z) := by
  intro i
  obtain ⟨a,ha,ea⟩ := hx i
  obtain ⟨b,hb,eb⟩ := hy i
  obtain ⟨c,hc,ec⟩ := hz i
  refine ⟨_, box_majority_bound ha hb hc, ?_⟩
  rw [RCLike.ofReal_div, RCLike.ofReal_sub, RCLike.ofReal_add, RCLike.ofReal_add,
    RCLike.ofReal_mul, RCLike.ofReal_mul]
  rw [RCLike.ofReal_ofNat]
  simp [majority, ea, eb, ec, div_eq_inv_mul]

end

/-! ## Amplification on three disjoint supports -/

section

abbrev Bil (𝕜 : Type) [RCLike 𝕜] := V 𝕜 →ₗ[𝕜] V 𝕜 →ₗ[𝕜] 𝕜

def High (B : Bil 𝕜) (δ : ℝ) (s : Finset ℕ) : Prop :=
  ∃ x y : V 𝕜, On x s ∧ ‖x‖ ≤ 1 ∧ Box y ∧ δ < ‖B x y‖

variable {B : Bil 𝕜} {δ : ℝ} {s t u : Finset ℕ}

/-- Align phases on the disjoint side. -/
theorem High.aligned (h : High B δ s) (hd : 0 ≤ δ) :
    ∃ (x y : V 𝕜) (r : ℝ), On x s ∧ ‖x‖ ≤ 1 ∧ Box y ∧ δ < r ∧ B x y = (r : 𝕜) := by
  obtain ⟨x,y,hx,h1,hy,he⟩ := h
  have hn : 0 < ‖B x y‖ := hd.trans_lt he
  let a := (‖B x y‖ : 𝕜) / B x y
  have ha : ‖a‖ = 1 := by
    unfold a
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hn, div_self hn.ne']
  refine ⟨a • x,y,‖B x y‖,?_,?_,hy,he,?_⟩
  · intro i hi
    simp [hx i hi]
  · rwa [norm_smul, ha, one_mul]
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ (norm_pos_iff.mp hn)

set_option maxHeartbeats 800000 in
theorem majority_identity (B : Bil 𝕜) (a b c x y z : V 𝕜) :
    2 * (B a x + B b y + B c z) =
      B (a+b+c) (majority x y z) +
      B (a+ -b+ -c) (majority x (-y) (-z)) +
      B (-a+b+ -c) (majority (-x) y (-z)) +
      B (-a+ -b+c) (majority (-x) (-y) z) := by
  have e₁ : x * (-y) * (-z) = x*y*z := by ext i; simp
  have e₂ : (-x) * y * (-z) = x*y*z := by ext i; simp
  have e₃ : (-x) * (-y) * z = x*y*z := by ext i; simp
  simp only [majority, e₁, e₂, e₃, map_add, map_neg, LinearMap.add_apply,
    LinearMap.neg_apply, map_smul, smul_eq_mul, map_sub]
  ring

theorem High.three (hd : 0 ≤ δ) (hs : High B δ s) (ht : High B δ t) (hu : High B δ u)
    (dst : Disjoint s t) (du : Disjoint (s∪t) u) :
    High B (3/2*δ) (s∪t∪u) := by
  obtain ⟨a,x,r,ha,ha',hx,hr,e₁⟩ := hs.aligned hd
  obtain ⟨b,y,v,hb,hb',hy,hv,e₂⟩ := ht.aligned hd
  obtain ⟨c,z,w,hc,hc',hz,hw,e₃⟩ := hu.aligned hd
  by_contra hno
  have aux : ∀ {p q f g : V 𝕜}, On p s → On q t → On f u →
      ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → ‖f‖ ≤ 1 → Box g → ‖B (p+q+f) g‖ ≤ 3/2*δ := by
    intro p q f g hp hq hf hp' hq' hf' hg
    exact le_of_not_gt fun h => hno ⟨_,_,(hp.add hq).add hf,
      (hp.add hq).add_le hf du (hp.add_le hq dst hp' hq') hf',hg,h⟩
  have na : ‖-a‖ ≤ 1 := by rwa [norm_neg]
  have nb : ‖-b‖ ≤ 1 := by rwa [norm_neg]
  have nc : ‖-c‖ ≤ 1 := by rwa [norm_neg]
  have est : ‖2 * (B a x + B b y + B c z)‖ ≤ 3/2*δ + 3/2*δ + 3/2*δ + 3/2*δ := by
    rw [majority_identity]
    apply (norm_add_le _ _).trans
    refine add_le_add ((norm_add_le _ _).trans ?_)
      (aux ha.neg hb.neg hc na nb hc' (hx.neg.majority_mem hy.neg hz))
    refine add_le_add ((norm_add_le _ _).trans ?_)
      (aux ha.neg hb hc.neg na hb' nc (hx.neg.majority_mem hy hz.neg))
    exact add_le_add (aux ha hb hc ha' hb' hc' (hx.majority_mem hy hz))
      (aux ha hb.neg hc.neg ha' nb nc (hx.majority_mem hy.neg hz.neg))
  rw [e₁,e₂,e₃,← RCLike.ofReal_add,← RCLike.ofReal_add,← RCLike.ofReal_ofNat,
    ← RCLike.ofReal_mul, RCLike.norm_ofReal] at est
  linarith [(le_abs_self _).trans est]

end

/-! ## Packing bounds -/

section

def Pack (P : Finset ℕ → Prop) (s : Finset ℕ) (n : ℕ) : Prop :=
  ∃ f : ℕ → Finset ℕ, (∀ i < n, f i ⊆ s ∧ P (f i)) ∧
    ∀ i j, i < j → j < n → Disjoint (f i) (f j)

variable {P : Finset ℕ → Prop} {s t : Finset ℕ} {m n : ℕ}

theorem pack_zero (P : Finset ℕ → Prop) (s : Finset ℕ) : Pack P s 0 :=
  ⟨fun _ => ∅, by simp, by simp⟩

theorem Pack.weaken (h : Pack P s n) (hst : s ⊆ t) (hmn : m ≤ n) : Pack P t m := by
  obtain ⟨f,hf,hd⟩ := h
  exact ⟨f, fun i hi => ⟨(hf i (hi.trans_le hmn)).1.trans hst,(hf i (hi.trans_le hmn)).2⟩,
    fun i j hij hj => hd i j hij (hj.trans_le hmn)⟩

theorem Pack.grow (h : Pack P s n) (hst : s ⊆ t) (hp : P (t \ s)) :
    Pack P t (n+1) := by
  obtain ⟨f,hf,hd⟩ := h
  refine ⟨fun i => if i = n then t \ s else f i, ?_, ?_⟩
  · intro i hi
    dsimp only
    split
    · exact ⟨sdiff_subset, hp⟩
    · exact ⟨(hf i (by omega)).1.trans hst, (hf i (by omega)).2⟩
  · intro i j hij hj
    dsimp only
    rw [if_neg (show i ≠ n by omega)]
    split
    · exact disjoint_left.mpr fun _ hx hy =>
        (mem_sdiff.mp hy).2 ((hf i (by omega)).1 hx)
    · exact hd i j hij (by omega)

variable {B : Bil 𝕜} {δ M : ℝ}

theorem Pack.compress (h : Pack (High B δ) s (n*3)) (hd : 0 ≤ δ) :
    Pack (High B (3/2*δ)) s n := by
  obtain ⟨f,hf,hp⟩ := h
  refine ⟨fun i => f (3*i) ∪ f (3*i+1) ∪ f (3*i+2), ?_, ?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := hf (3*i) (by omega)
    obtain ⟨c,d⟩ := hf (3*i+1) (by omega)
    obtain ⟨e,g⟩ := hf (3*i+2) (by omega)
    exact ⟨union_subset (union_subset a c) e, b.three hd d g
      (hp _ _ (by omega) (by omega))
      (disjoint_union_left.mpr ⟨hp _ _ (by omega) (by omega),hp _ _ (by omega) (by omega)⟩)⟩
  · intro i j hij hj
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | constructor | exact hp _ _ (by omega) (by omega)

theorem Pack.amplify (h : Pack (High B δ) s (3^n)) (hd : 0 ≤ δ) :
    ∃ t, High B ((3/2)^n * δ) t := by
  induction n generalizing δ with
  | zero =>
    obtain ⟨f,hf,_⟩ := h
    simpa using (show ∃ t, High B δ t from ⟨_, (hf 0 (by simp)).2⟩)
  | succ n ih =>
    rw [pow_succ] at h
    rw [pow_succ, mul_assoc]
    exact ih (h.compress hd) (by positivity)

def Limited (B : Bil 𝕜) (M : ℝ) : Prop :=
  ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖B x y‖ ≤ M

theorem pack_uniform (M : ℝ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ (B : Bil 𝕜), Limited B M → ∀ s n, Pack (High B δ) s n → n ≤ N := by
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (M/δ) (show 1 < (3/2:ℝ) by norm_num)
  refine ⟨3^l,?_⟩
  intro B hB s n h
  by_contra! hn
  obtain ⟨_,x,y,_,hx,hy,hxy⟩ := (h.weaken (Finset.Subset.refl s) hn.le).amplify hd.le
  exact ((div_lt_iff₀ hd).mp hl).not_ge (hxy.le.trans (hB _ _ hx hy.le))

end

/-! ## Counting exceptional regions -/

section

def capacity (P : Finset ℕ → Prop) (s : Finset ℕ) : ℕ := sSup {n | Pack P s n}

variable {P : Finset ℕ → Prop} {N : ℕ}

theorem cap_spec (h : ∀ s n, Pack P s n → n ≤ N) :
    (∀ s, capacity P s ≤ N) ∧ Monotone (capacity P) ∧
    ∀ s t, s ⊆ t → P (t \ s) → capacity P s < capacity P t := by
  have hb (s : Finset ℕ) : BddAbove {n | Pack P s n} := ⟨N,fun n => h s n⟩
  have hp (s : Finset ℕ) : Pack P s (capacity P s) :=
    Nat.sSup_mem (s := {n | Pack P s n}) ⟨0,pack_zero P s⟩ (hb s)
  refine ⟨fun s => h _ _ (hp s), ?_, ?_⟩
  · intro s t hst
    exact le_csSup (hb t) ((hp s).weaken hst le_rfl)
  · intro s t hst hs
    exact Nat.succ_le_iff.mp (le_csSup (hb t) ((hp s).grow hst hs))

/-- The point evaluations pulled back to the algebraic tensor product. -/
structure Family (𝕜 K : Type) [RCLike 𝕜] [TopologicalSpace K] where
  f : K → Form 𝕜
  cont : ∀ z, Continuous fun k => f k z
  bound : ℝ
  nn : 0 ≤ bound
  limit : ∀ k, Limited (atom.compr₂ (f k)) bound

variable {K : Type} [TopologicalSpace K] {T : Family 𝕜 K} {δ : ℝ}

/-- A uniform integer bound on the number of disjoint exceptional regions.
Both row and column restrictions are counted. -/
structure Gauge (T : Family 𝕜 K) (δ : ℝ) where
  q : K → Finset ℕ → ℕ
  N : ℕ
  bdd : ∀ k s, q k s ≤ N
  mono : ∀ k, Monotone (q k)
  small : ∀ k s t, s ⊆ t → q k s = q k t →
    ∀ x y, Box x → Box y → (On x (t \ s) ∨ On y (t \ s)) → ‖T.f k (atom x y)‖ ≤ δ

theorem makeGauge (T : Family 𝕜 K) (hd : 0 < δ) : Nonempty (Gauge T δ) := by
  obtain ⟨n,hn⟩ := pack_uniform (𝕜 := 𝕜) T.bound hd
  let B : K → Bil 𝕜 := fun k => atom.compr₂ (T.f k)
  have h₁ (k : K) := cap_spec (hn (B k) (T.limit k))
  have h₂ (k : K) := cap_spec (hn (B k).flip (fun x y hx hy => T.limit k y x hy hx))
  refine ⟨⟨fun k s => capacity (High (B k) δ) s + capacity (High (B k).flip δ) s,
    n+n,fun k s => Nat.add_le_add ((h₁ k).1 s) ((h₂ k).1 s),
    fun k _ _ h => Nat.add_le_add ((h₁ k).2.1 h) ((h₂ k).2.1 h),?_⟩⟩
  intro k s t hst he x y hx hy ho
  by_contra! h
  rcases ho with ha | ha
  · exact (Nat.add_lt_add_of_lt_of_le
      ((h₁ k).2.2 s t hst ⟨x,y,ha,hx.le,hy,h⟩) ((h₂ k).2.1 hst)).ne he
  · exact (Nat.add_lt_add_of_le_of_lt
      ((h₁ k).2.1 hst) ((h₂ k).2.2 s t hst ⟨y,x,ha,hy.le,hx,h⟩)).ne he

theorem Gauge.exhaust (g : Gauge T δ) (k : K) :
    ∃ s : Finset ℕ, ∀ t, s ⊆ t → g.q k s = g.q k t := by
  have hb : BddAbove (Set.range (g.q k)) := ⟨g.N, by rintro _ ⟨t,rfl⟩; exact g.bdd k t⟩
  obtain ⟨s,hs⟩ := Nat.sSup_mem (Set.range_nonempty (g.q k)) hb
  exact ⟨s,fun t hst => le_antisymm (g.mono k hst)
    (hs.symm ▸ le_csSup hb (Set.mem_range_self t))⟩

end

/-! ## Grafting weighted trees -/

section

abbrev Blocks := ℕ → Finset ℕ

def Separate (A : Blocks) : Prop := ∀ ⦃i j⦄, i ≠ j → Disjoint (A i) (A j)

structure Split (a b c d : Finset ℕ) : Prop where
  ab : Disjoint a b
  cd : Disjoint c d
  both : Disjoint (a∪b) (c∪d)

variable {A D : Blocks} {a b c d : Finset ℕ}

theorem Separate.disj (hs : Separate A) (hab : Disjoint a b) :
    Disjoint (a.biUnion A) (b.biUnion A) := by
  rw [disjoint_biUnion_left]
  intro i hi
  rw [disjoint_biUnion_right]
  exact fun j hj => hs (fun e => disjoint_left.mp hab hi (e.symm ▸ hj))

theorem Split.lift (p : Split a b c d) (hs : Separate A) :
    Split (a.biUnion A) (b.biUnion A) (c.biUnion A) (d.biUnion A) :=
  ⟨hs.disj p.ab,hs.disj p.cd,by simpa only [union_biUnion] using hs.disj p.both⟩

theorem Separate.avoid (hs : Separate A) (u : Finset ℕ) :
    ∃ m : Finset ℕ, ∀ I : Finset ℕ, Disjoint I m → Disjoint (I.biUnion A) u := by
  have h (x : ℕ) : ∃ j, ∀ i, x ∈ A i → i = j := by
    by_cases h : ∃ i, x ∈ A i
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun i hi => by_contra fun e => disjoint_left.mp (hs e) hi hj⟩
    · exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose f hf using h
  refine ⟨u.image f,fun I hd => disjoint_left.mpr ?_⟩
  intro x hx hu
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp hd hi (mem_image.mpr ⟨x,hu,(hf x i ha).symm⟩)

/-- A weighted four-way tree. Its height is the sum of the weights along
any root-to-leaf path. Leaf indices are drawn from the supply A. -/
inductive Tree (A : Blocks) : Finset ℕ → ℝ → W 𝕜 → Prop
  | leaf (i : ℕ) : Tree A {i} 0 0
  | join {a b c d : Finset ℕ} {h r : ℝ} {x y z w : W 𝕜}
      (p : Split a b c d) (hr : 0 ≤ r)
      (ha : Tree A a h x) (hb : Tree A b h y) (hc : Tree A c h z) (hd : Tree A d h w) :
      Tree A (a∪b∪(c∪d)) (h+r) (x+y+(z+w) + (r : 𝕜) •
        atom (mark (a.biUnion A) - mark (b.biUnion A))
          (mark (c.biUnion A) - mark (d.biUnion A)))

variable {I : Finset ℕ} {h : ℝ} {x : W 𝕜}

theorem Tree.nonempty (hx : Tree A I h x) : I.Nonempty := by
  induction hx with
  | leaf i => exact singleton_nonempty _
  | join _ _ _ _ _ _ ih _ _ _ => exact (ih.mono subset_union_left).mono subset_union_left

theorem Tree.scale (hx : Tree A I h x) {t : ℝ} (ht : 0 ≤ t) :
    Tree A I (t*h) ((t:𝕜) • x) := by
  induction hx with
  | leaf i => simpa using (Tree.leaf (𝕜 := 𝕜) (A := A) i)
  | join p hr _ _ _ _ ia ib ic id =>
    simpa only [mul_add, smul_add, RCLike.ofReal_mul, smul_smul] using
      Tree.join p (mul_nonneg ht hr) ia ib ic id

/-- Replace each selected leaf of the outer tree by an entire inner tree.
All these roots see exactly the signs assigned by the outer tree. -/
theorem Tree.graft {e : ℝ} {z : ℕ → W 𝕜} (hs : Separate D)
    (inner : ∀ i, Tree A (D i) e (z i))
    (outer : Tree (fun i => (D i).biUnion A) I h x) :
    Tree A (I.biUnion D) (e+h) ((∑ i ∈ I, z i) + x) := by
  induction outer with
  | leaf i => simpa using inner i
  | @join a b c d h r x y z' w p hr _ _ _ _ ia ib ic id =>
    rw [union_biUnion, union_biUnion, union_biUnion, sum_union p.both, sum_union p.ab,
      sum_union p.cd, ← add_assoc e h r]
    have step := Tree.join (p.lift hs) hr ia ib ic id
    simp only [biUnion_biUnion] at step
    convert step using 1
    abel

theorem tree_one (A : Blocks) (m : Finset ℕ) :
    ∃ I z, Disjoint I m ∧ Tree (𝕜 := 𝕜) A I 1 z := by
  obtain ⟨n,hn⟩ := m.bddAbove
  have p : Split {n+1} {n+2} {n+3} {n+4} := by
    constructor <;> simp
  have dm (i : ℕ) (hi : n < i) : Disjoint {i} m :=
    disjoint_singleton_left.mpr fun hm => hi.not_ge (hn hm)
  have ht := Tree.join (𝕜 := 𝕜) (A := A) p (show (0:ℝ) ≤ 1 by norm_num)
    (.leaf _) (.leaf _) (.leaf _) (.leaf _)
  rw [zero_add (1:ℝ)] at ht
  exact ⟨_,_,disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨dm (n+1) (by omega),
    dm (n+2) (by omega)⟩,disjoint_union_left.mpr ⟨dm (n+3) (by omega),dm (n+4) (by omega)⟩⟩,ht⟩

end

/-! ## Rectangles avoiding a square -/

section

variable {s t u : Finset ℕ} {x y a b : V 𝕜}

def Vanish (x : V 𝕜) (u : Finset ℕ) : Prop := ∀ i ∈ u, x i = 0

theorem On.vanish (hx : On x s) (hd : Disjoint s u) : Vanish x u :=
  fun i hi => hx i (disjoint_right.mp hd hi)

theorem Vanish.add (hx : Vanish x u) (hy : Vanish y u) : Vanish (x+y) u := by
  intro i hi
  simp [hx i hi, hy i hi]

theorem Vanish.sdiff (hv : Vanish x u) (hx : On x s) : On x (s \ u) := by
  intro i hi
  by_cases his : i ∈ s
  · exact hv i (by_contra fun e => hi (mem_sdiff.mpr ⟨his,e⟩))
  · exact hx i his

theorem On.box_add (hx : On x s) (hy : On y t) (hd : Disjoint s t) (bx : Box x) (by' : Box y) :
    Box (x+y) := by
  intro i
  by_cases hi : i ∈ s
  · simpa [hy i (disjoint_left.mp hd hi)] using bx i
  · simpa [hx i hi] using by' i

/-- A unit rectangle supported in s, missing the whole subsquare u × u. -/
structure Rect (s u : Finset ℕ) (x y : V 𝕜) : Prop where
  bx : Box x
  by' : Box y
  ox : On x s
  oy : On y s
  miss : Vanish x u ∨ Vanish y u

theorem Rect.neg (r : Rect s u x y) : Rect s u (-x) (-y) := by
  refine ⟨r.bx.neg, r.by'.neg, r.ox.neg, r.oy.neg, ?_⟩
  rcases r.miss with h|h
  · exact .inl (fun i hi => by simp [h i hi])
  · exact .inr (fun i hi => by simp [h i hi])

theorem Rect.add (r : Rect s u x y) (q : Rect t u a b)
    (hd : Disjoint s t) (hm : Disjoint s u ∨ Disjoint t u) :
    Rect (s∪t) u (x+a) (y+b) := by
  refine ⟨r.ox.box_add q.ox hd r.bx q.bx,r.oy.box_add q.oy hd r.by' q.by',
    r.ox.add q.ox,r.oy.add q.oy,?_⟩
  rcases hm with e|e
  · exact q.miss.imp (r.ox.vanish e).add (r.oy.vanish e).add
  · exact r.miss.imp (fun h => h.add (q.ox.vanish e)) (fun h => h.add (q.oy.vanish e))

def score (L : Form 𝕜) (x y : V 𝕜) := RCLike.re (L (atom x y))

theorem Rect.combine (r : Rect s u x y) (q : Rect t u a b)
    (hd : Disjoint s t) (hm : Disjoint s u ∨ Disjoint t u) (L : Form 𝕜) :
    ∃ p q, Rect (s∪t) u p q ∧ score L x y + score L a b ≤ score L p q := by
  have e : score L (x+a) (y+b) + score L (x+ -a) (y+ -b) =
      2*(score L x y + score L a b) := by
    let B := atom.compr₂ L
    change RCLike.re (B (x+a) (y+b)) + RCLike.re (B (x+ -a) (y+ -b)) =
      2*(RCLike.re (B x y) + RCLike.re (B a b))
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
    ring
  rcases le_total (score L (x+a) (y+b)) (score L (x+ -a) (y+ -b)) with h|h
  · exact ⟨_,_,r.add q.neg hd hm,by linarith⟩
  · exact ⟨_,_,r.add q hd hm,by linarith⟩

theorem phase (z : 𝕜) : ∃ a : 𝕜, ‖a‖ ≤ 1 ∧ RCLike.re (a*z) = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨0, by simp, by simp [h]⟩
  refine ⟨(‖z‖ : 𝕜)/z,?_,?_⟩
  · rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]
  · rw [div_mul_cancel₀ _ h, RCLike.ofReal_re]

end

/-! ## A single rectangle for a linear score -/

section

variable {A : Blocks} {a b I : Finset ℕ} {x : W 𝕜} {h : ℝ}

theorem Separate.except (hs : Separate A) (hd : Disjoint a b) (j : ℕ) :
    Disjoint (a.biUnion A) (A j) ∨ Disjoint (b.biUnion A) (A j) := by
  by_cases hj : j ∈ a
  · exact .inr ((disjoint_biUnion_left _ _ _).mpr fun i hi =>
      hs (fun e => disjoint_left.mp hd hj (e ▸ hi)))
  · exact .inl ((disjoint_biUnion_left _ _ _).mpr fun i hi => hs (fun e => hj (e ▸ hi)))

theorem Tree.nn (hx : Tree A I h x) : 0 ≤ h := by
  induction hx with
  | leaf i => exact le_rfl
  | join _ hr _ _ _ _ ia _ _ _ => exact add_nonneg ia hr

/- For any linear score, one rectangle avoiding a prescribed leaf square
dominates the average score per level. For disjoint blocks combine rectangles
by choosing one of two simultaneous sign changes in both factors. -/
set_option maxHeartbeats 1200000 in
theorem Tree.dominate (hx : Tree A I h x) (hs : Separate A) (L : Form 𝕜) (j : ℕ) :
    ∃ p q, Rect (I.biUnion A) (A j) p q ∧ RCLike.re (L x) ≤ h * score L p q := by
  induction hx with
  | leaf i =>
    have hb : Box (0 : V 𝕜) := fun _ => ⟨0, by simp, by simp⟩
    exact ⟨0,0,⟨hb,hb,fun _ _ => rfl,fun _ _ => rfl,.inl (fun _ _ => rfl)⟩,by simp⟩
  | @join a b c d h r x y z w e hr ha _ _ _ ia ib ic id =>
    obtain ⟨ax,ay,ra,ea⟩ := ia
    obtain ⟨bx,by',rb,eb⟩ := ib
    obtain ⟨cx,cy,rc,ec⟩ := ic
    obtain ⟨dx,dy,rd,ed⟩ := id
    have p := e.lift hs
    obtain ⟨u,v,ruv,euv⟩ := ra.combine rb p.ab (hs.except e.ab j) L
    obtain ⟨s,t,rst,est⟩ := rc.combine rd p.cd (hs.except e.cd j) L
    have hm := hs.except e.both j
    simp only [union_biUnion] at hm ⊢
    obtain ⟨g,k,rgk,egk⟩ := ruv.combine rst p.both hm L
    let l : V 𝕜 := contrast (a.biUnion A) (b.biUnion A)
    let f : V 𝕜 := contrast (c.biUnion A) (d.biUnion A)
    have hl : On l (a.biUnion A ∪ b.biUnion A) := contrast_on _ _
    have hf : On f (c.biUnion A ∪ d.biUnion A) := contrast_on _ _
    have rlf : Rect (a.biUnion A ∪ b.biUnion A ∪ (c.biUnion A ∪ d.biUnion A)) (A j) l f :=
      ⟨contrast_box _ _,contrast_box _ _,hl.mono subset_union_left,hf.mono subset_union_right,
        hm.imp hl.vanish hf.vanish⟩
    have lower : RCLike.re (L x) + RCLike.re (L y) + (RCLike.re (L z) + RCLike.re (L w))
        ≤ h * score L g k := by
      have h₀ : score L ax ay + score L bx by' + (score L cx cy + score L dx dy) ≤
          score L g k := (add_le_add euv est).trans egk
      apply (add_le_add (add_le_add ea eb) (add_le_add ec ed)).trans
      simpa only [mul_add] using mul_le_mul_of_nonneg_left h₀ ha.nn
    have e₀ : RCLike.re (L (x+y+(z+w) + (r:𝕜) • atom l f)) ≤
        h * score L g k + r * score L l f := by
      simp only [map_add, map_smul, smul_eq_mul, RCLike.re_ofReal_mul]
      exact add_le_add_left lower _
    rcases le_total (score L g k) (score L l f) with e|e
    · refine ⟨l,f,rlf,e₀.trans ?_⟩
      rw [add_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left e ha.nn) _
    · refine ⟨g,k,rgk,e₀.trans ?_⟩
      rw [add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left e hr) _

theorem Tree.cost (hx : Tree A I h x) (hs : Separate A) (L : Form 𝕜) (j : ℕ) {C : ℝ}
    (hl : ∀ p q, Rect (I.biUnion A) (A j) p q → ‖L (atom p q)‖ ≤ C) :
    ‖L x‖ ≤ h * C := by
  obtain ⟨a,ha,e⟩ := phase (L x)
  obtain ⟨p,q,r,t⟩ := hx.dominate hs (a • L) j
  rw [LinearMap.smul_apply,smul_eq_mul,e] at t
  apply t.trans
  apply mul_le_mul_of_nonneg_left _ hx.nn
  unfold score
  rw [LinearMap.smul_apply, smul_eq_mul]
  apply (RCLike.re_le_norm _).trans
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hl p q r)

end

/-! ## Induction on countable compact spaces -/

section

open CantorBendixson

/-- Induction on closed pieces of a countable compact metric space. At a
successor step it is enough to avoid one finite set. -/
theorem scattered_induction {K : Type} [MetricSpace K] [CompactSpace K] [Countable K]
    {Q : Set K → Prop} (empty : Q ∅)
    (step : ∀ (L : Set K), IsClosed L → ∀ (P : Set K), P.Finite →
      (∀ H : Set K, IsClosed H → H ⊆ L → Disjoint H P → Q H) → Q L) :
    Q Set.univ := by
  have aux : ∀ a : Ordinal, ∀ L : Set K, IsClosed L → L ∩ (Set.univ : Set K)ᵈ[a] = ∅ →
      Q L := by
    intro a
    induction a using Ordinal.limitRecOn with
    | zero =>
      intro L _ hd
      rw [iteratedDerivedSet_zero, Set.inter_univ] at hd
      rwa [hd]
    | add_one a ih =>
      intro L hL hd
      let D := (Set.univ : Set K)ᵈ[a]
      have hc : IsClosed D := isClosed_iteratedDerivedSet isClosed_univ a
      have hf : (L ∩ D).Finite := by
        by_contra hinf
        obtain ⟨x,hx,hax⟩ := Set.Infinite.exists_accPt_of_subset_isCompact
          hinf (hL.inter hc).isCompact (Set.Subset.refl _)
        have hx' : x ∈ L ∩ (Set.univ : Set K)ᵈ[a+1] := by
          rw [iteratedDerivedSet_succ]
          exact ⟨hx.1, derivedSet_mono (L ∩ D) D Set.inter_subset_right hax, hx.2⟩
        rw [hd] at hx'
        exact hx'
      apply step L hL (L ∩ D) hf
      intro H hH hsub hdis
      apply ih H hH
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
        Set.disjoint_left.mp hdis hx.1 ⟨hsub hx.1, hx.2⟩
    | limit a ha ih =>
      intro L hL hd
      rw [iteratedDerivedSet_limit ha] at hd
      let _ : Nonempty (Set.Iio a) := ⟨⟨⊥,ha.bot_lt⟩⟩
      obtain ⟨b,hb⟩ := hL.isCompact.elim_directed_family_closed
        (fun i : Set.Iio a => (Set.univ : Set K)ᵈ[i])
        (fun i => isClosed_iteratedDerivedSet isClosed_univ i) hd
        (fun i j => ⟨max i j, iteratedDerivedSet_antitone _ (show (i : Ordinal) ≤ ↑(max i j) from le_max_left i j),
          iteratedDerivedSet_antitone _ (show (j : Ordinal) ≤ ↑(max i j) from le_max_right i j)⟩)
      exact ih b b.2 L hL hb
  obtain ⟨a,ha⟩ := iteratedDerivedSet_mem_fixedPoints (Set.univ : Set K)
  apply aux a Set.univ isClosed_univ
  rw [Set.univ_inter, ← perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints ha]
  by_contra h
  obtain ⟨f, -, -, hf⟩ := (perfect_perfectKernel isClosed_univ).exists_nat_bool_injection
    (Set.nonempty_iff_ne_empty.mpr h)
  obtain ⟨g, hg⟩ := countable_iff_exists_surjective.mp hf.countable
  obtain ⟨n, hn⟩ := hg (fun i => !(g i i))
  have hn' : g n n = !(g n n) := congrFun hn n
  cases e : g n n <;> simp [e] at hn'

end

/-! ## Smallness on finite sets and the cost of a new layer -/

section

variable {K : Type} [TopologicalSpace K] {T : Family 𝕜 K} {δ : ℝ}
  {A : Blocks} {I : Finset ℕ} {z : W 𝕜} {L H P : Set K}

/-- No tail of any disjoint supply can be normed on this set by T
on all height-one trees. -/
def Quiet (T : Family 𝕜 K) (L : Set K) : Prop :=
  ∀ (A : Blocks), Separate A → ∀ (m : Finset ℕ) (ε : ℝ), 0 < ε →
    ∃ I z, Disjoint I m ∧ Tree A I 1 z ∧ ∀ k ∈ L, ‖T.f k z‖ ≤ ε

theorem quiet_empty (T : Family 𝕜 K) : Quiet T ∅ := by
  intro A _ m ε _
  obtain ⟨I,z,h₁,h₂⟩ := tree_one (𝕜 := 𝕜) A m
  exact ⟨I,z,h₁,h₂,by simp⟩

theorem Gauge.far (g : Gauge T δ) (hs : Separate A) (k : K) :
    ∃ m : Finset ℕ, ∀ I z, Disjoint I m → Tree A I 1 z → ‖T.f k z‖ ≤ δ := by
  obtain ⟨s,he⟩ := g.exhaust k
  obtain ⟨m,hm⟩ := hs.avoid s
  refine ⟨m,?_⟩
  intro I z hd ht
  have sub : I.biUnion A ⊆ (s ∪ I.biUnion A) \ s := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_union_right _ hi,disjoint_left.mp (hm I hd) hi⟩
  rw [← one_mul δ]
  apply ht.cost hs (T.f k) 0
  intro x y r
  exact g.small k s _ subset_union_left (he _ subset_union_left)
    x y r.bx r.by' (.inl (r.ox.mono sub))

theorem Quiet.add_finite (qh : Quiet T H) (hf : P.Finite) : Quiet T (H ∪ P) := by
  intro A hs m ε he
  obtain ⟨g⟩ := makeGauge T he
  choose u hu using g.far hs
  obtain ⟨I,z,hd,ht,hq⟩ := qh A hs (m ∪ hf.toFinset.biUnion u) ε he
  obtain ⟨hd₁,hd₂⟩ := disjoint_union_right.mp hd
  refine ⟨I,z,hd₁,ht,fun k hk => hk.elim (hq k) (fun hp => hu k I z ?_ ht)⟩
  exact (disjoint_biUnion_right _ _ _).mp hd₂ k (hf.mem_toFinset.mpr hp)

/-- Charge a new layer either to the small tolerance, or to a strict increase
in the number of disjoint exceptional sets. -/
theorem Gauge.pay (g : Gauge T δ) (hd : 0 < δ) (hs : Separate A)
    (ht : Tree A I 1 z) (k : K) {j : ℕ} (hj : j ∈ I) :
    T.bound * g.q k (A j) + ‖T.f k z‖ ≤ T.bound * g.q k (I.biUnion A) + δ := by
  have hsub : A j ⊆ I.biUnion A := fun a ha => mem_biUnion.mpr ⟨j,hj,ha⟩
  rcases (g.mono k hsub).eq_or_lt with h|h
  · rw [h]
    apply add_le_add_right
    rw [← one_mul δ]
    apply ht.cost hs (T.f k) j
    intro x y r
    exact g.small k _ _ hsub h x y r.bx r.by'
      (r.miss.imp (fun c => c.sdiff r.ox) (fun c => c.sdiff r.oy))
  · have h₁ : ‖T.f k z‖ ≤ 1 * T.bound :=
      ht.cost hs (T.f k) j (fun _ _ r => T.limit k _ _ r.bx.le r.by'.le)
    have h₂ : (g.q k (A j) : ℝ) + 1 ≤ g.q k (I.biUnion A) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left h₂ T.nn]

end

/-! ## Selecting a sequence of disjoint cells -/

section

/-- A dependent choice with constraints on every preceding term. -/
theorem sequence_of_extensions (U : ℕ → Type)
    (R : ∀ i j, U i → U j → Prop)
    (h : ∀ n, ∀ f : ∀ i : Fin n, U i, ∃ y : U n, ∀ i : Fin n, R i n (f i) y) :
    ∃ f : ∀ i, U i, ∀ i j, i < j → R i j (f i) (f j) := by
  let F (n : ℕ) (f : ∀ i, i < n → U i) : U n := (h n (fun i => f i i.isLt)).choose
  let g := Nat.lt_wfRel.wf.fix (C := U) F
  refine ⟨g,?_⟩
  intro i j hij
  have gj : g j = F j (fun k _ => g k) := WellFounded.fix_eq _ _ _
  rw [gj]
  exact (h j (fun k => g k)).choose_spec ⟨i,hij⟩

variable {K : Type} [TopologicalSpace K] {T : Family 𝕜 K} {δ : ℝ}
  {A : Blocks} {L H P : Set K} {g : Gauge T δ}

/-- At level n the total charge is a small amount per level plus a
uniformly bounded number of exceptions, separately for every point. -/
structure Cell (g : Gauge T δ) (L E : Set K) (n : ℕ) (A : Blocks)
    (m : Finset ℕ) (ε : ℝ) where
  I : Finset ℕ
  z : W 𝕜
  disj : Disjoint I m
  tree : Tree A I (n : ℝ) z
  small : ∀ k ∈ E, ‖T.f k z‖ ≤ ε
  control : ∀ k ∈ L, ‖T.f k z‖ ≤ (n:ℝ)*δ + T.bound * g.q k (I.biUnion A) + ε

def Stage (g : Gauge T δ) (L P : Set K) (n : ℕ) : Prop :=
  ∀ H : Set K, IsClosed H → H ⊆ L → Disjoint H P →
    ∀ (A : Blocks), Separate A → ∀ (m : Finset ℕ) (ε : ℝ), 0 < ε →
      Nonempty (Cell g L (H ∪ P) n A m ε)

theorem stage_zero (g : Gauge T δ) (L P : Set K) : Stage g L P 0 := by
  intro H _ _ _ A hs m ε he
  obtain ⟨n,hn⟩ := m.bddAbove
  refine ⟨⟨{n+1},0,disjoint_singleton_left.mpr (fun h => (Nat.lt_succ_self n).not_ge (hn h)),
    by simpa using (Tree.leaf (A := A) (𝕜 := 𝕜) (n+1)),?_,?_⟩⟩
  · intro k hk
    simpa using he.le
  · intro k hk
    have h := T.nn
    simp only [map_zero,norm_zero,Nat.cast_zero,zero_mul,zero_add]
    positivity

/-- The closed dangerous sets of earlier cells are added to H as we
proceed, so at most one cell can be large at any given point. -/
theorem cells {n : ℕ} (ih : Stage g L P n) (hL : IsClosed L)
    (hc : IsClosed H) (hl : H ⊆ L) (hp : Disjoint H P)
    (hs : Separate A) (m : Finset ℕ) (e : ℕ → ℝ) (he : ∀ i, 0 < e i) :
    ∃ f : ∀ i, Cell g L (H ∪ P) n A m (e i/2),
      ∀ i j, i < j → Disjoint (f i).I (f j).I ∧
        ∀ k ∈ L, e i ≤ ‖T.f k (f i).z‖ → ‖T.f k (f j).z‖ < e j := by
  refine sequence_of_extensions (fun i => Cell g L (H ∪ P) n A m (e i/2))
    (fun i j x y => Disjoint x.I y.I ∧ ∀ k ∈ L, e i ≤ ‖T.f k x.z‖ → ‖T.f k y.z‖ < e j) ?_
  intro j f
  let bad (i : Fin j) := L ∩ {k | e i ≤ ‖T.f k (f i).z‖}
  have cb (i : Fin j) : IsClosed (bad i) :=
    hL.inter (isClosed_le continuous_const (T.cont _).norm)
  have sub : H ∪ ⋃ i, bad i ⊆ L := Set.union_subset hl
    (Set.iUnion_subset fun _ => Set.inter_subset_left)
  have dis : Disjoint (H ∪ ⋃ i, bad i) P := by
    apply Set.disjoint_left.mpr
    rintro k (hk | hk) hkp
    · exact Set.disjoint_left.mp hp hk hkp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hk
    exact (not_lt_of_ge hi.2) (lt_of_le_of_lt ((f i).small k (Or.inr hkp))
      (half_lt_self (he i)))
  obtain ⟨x⟩ := ih _ (hc.union (isClosed_iUnion_of_finite cb)) sub dis A hs
    (m ∪ univ.biUnion fun i => (f i).I) _ (half_pos (he j))
  obtain ⟨d₁,d₂⟩ := disjoint_union_right.mp x.disj
  refine ⟨⟨x.I,x.z,d₁,x.tree,fun k hk => x.small k ?_,x.control⟩,?_⟩
  · exact hk.imp_left Or.inl
  intro i
  refine ⟨((disjoint_biUnion_right _ _ _).mp d₂ i (mem_univ i)).symm,?_⟩
  intro k hk he'
  exact lt_of_le_of_lt (x.small k (.inl (.inr (Set.mem_iUnion.mpr ⟨i,hk,he'⟩))))
    (half_lt_self (he j))

end

/-! ## Adding one to the height -/

section

variable {K : Type} [TopologicalSpace K] {T : Family 𝕜 K} {δ ε : ℝ}
  {A : Blocks} {L H P : Set K} {g : Gauge T δ} {e : ℕ → ℝ}

/-- A finite sum with at most one term above its assigned tolerance. -/
theorem sum_except {I : Finset ℕ} (hi : I.Nonempty) (z : ℕ → 𝕜)
    (h : ∀ i j, i < j → e i ≤ ‖z i‖ → ‖z j‖ < e j)
    (hs : ∀ s : Finset ℕ, ∑ i ∈ s, e i ≤ ε) :
    ∃ j ∈ I, ‖∑ i ∈ I, z i‖ ≤ ‖z j‖ + ε := by
  have aux : ∃ j ∈ I, ∀ i ∈ I.erase j, ‖z i‖ ≤ e i := by
    by_cases hn : ∃ j ∈ I, e j ≤ ‖z j‖
    · obtain ⟨j,hj,hex⟩ := hn
      refine ⟨j,hj,?_⟩
      intro i fi
      rcases (mem_erase.mp fi).1.lt_or_gt with lt|lt
      · exact le_of_not_gt fun g => (h i j lt g.le).not_ge hex
      · exact (h j i lt hex).le
    obtain ⟨j,hj⟩ := hi
    exact ⟨j,hj,fun i fi => le_of_not_gt fun g => hn ⟨i,(mem_erase.mp fi).2,g.le⟩⟩
  obtain ⟨j,hj,hg⟩ := aux
  refine ⟨j,hj,?_⟩
  rw [← add_sum_erase I z hj]
  exact (norm_add_le _ _).trans (add_le_add_right
    ((norm_sum_le _ _).trans ((sum_le_sum hg).trans (hs _))) _)

set_option maxHeartbeats 1500000 in
theorem stage_next {n : ℕ} (hd : 0 < δ) (hL : IsClosed L) (hf : P.Finite)
    (q : ∀ H : Set K, IsClosed H → H ⊆ L → Disjoint H P → Quiet T H)
    (ih : Stage g L P n) : Stage g L P (n+1) := by
  intro H hc hl hp A ha m ε he
  have he' : 0 < ε/4 := by positivity
  obtain ⟨e,ep,es⟩ := (Set.countable_univ (α := ℕ)).exists_pos_forall_sum_le he'
  have es' (s : Finset ℕ) : ∑ i ∈ s, e i ≤ ε/4 := es s (Set.subset_univ _)
  obtain ⟨f,cf⟩ := cells ih hL hc hl hp ha m e ep
  let D : Blocks := fun i => (f i).I
  let B : Blocks := fun i => (D i).biUnion A
  let z : ℕ → W 𝕜 := fun i => (f i).z
  have sd : Separate D := by
    intro i j hij
    rcases hij.lt_or_gt with h|h
    · exact (cf i j h).1
    · exact (cf j i h).1.symm
  have sb : Separate B := fun _ _ h => ha.disj (sd h)
  obtain ⟨J,y,_,hy,sy⟩ := (q H hc hl hp).add_finite hf B sb ∅ (ε/4) he'
  have ht := Tree.graft (A := A) (z := z) sd (fun i => (f i).tree) hy
  have hj : Disjoint (J.biUnion D) m :=
    (disjoint_biUnion_left _ _ _).mpr fun i _ => (f i).disj
  refine ⟨⟨_,_,hj,by rw [Nat.cast_succ]; exact ht,?_,?_⟩⟩
  · intro k hk
    rw [map_add, map_sum]
    have hb : ‖∑ i ∈ J, T.f k (z i)‖ ≤ ε/4 := by
      apply (norm_sum_le _ _).trans
      exact (sum_le_sum (fun i _ => ((f i).small k hk).trans (half_le_self (ep i).le))).trans (es' J)
    exact (norm_add_le _ _).trans ((add_le_add hb (sy k hk)).trans (by linarith))
  · intro k hk
    rw [map_add, map_sum, biUnion_biUnion, Nat.cast_succ]
    obtain ⟨j,hj',bound⟩ := sum_except hy.nonempty (fun i => T.f k (z i))
      (fun i j hij => (cf i j hij).2 k hk) es'
    have ej : e j ≤ ε/4 := by simpa using es' {j}
    have pay := g.pay hd sb hy k hj'
    have control : ‖T.f k (z j)‖ ≤ (n:ℝ)*δ + T.bound * g.q k (B j) + e j/2 :=
      (f j).control k hk
    apply (norm_add_le _ _).trans
    change _ ≤ ((n:ℝ) + 1)*δ + T.bound * g.q k (J.biUnion B) + ε
    linarith

end

/-! ## The upper estimate -/

section

/-- Every bounded continuous family indexed by a countable compact K
is uniformly arbitrarily small on some tree of height one. -/
theorem quiet_everywhere {K : Type} [MetricSpace K] [CompactSpace K] [Countable K]
    (T : Family 𝕜 K) : Quiet T Set.univ := by
  apply scattered_induction (Q := Quiet T) (quiet_empty T)
  intro L hc P hp ih A ha m ε he
  have hd := half_pos he
  obtain ⟨g⟩ := makeGauge T hd
  have hs (n : ℕ) : Stage g L P n := by
    induction n with
    | zero => exact stage_zero g L P
    | succ n hi => exact stage_next hd hc hp ih hi
  obtain ⟨n,hn⟩ := exists_nat_gt ((T.bound * g.N + 1) / (ε/2))
  have hb := T.nn
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  obtain ⟨x⟩ := hs n ∅ isClosed_empty (Set.empty_subset _) (by simp)
    A ha m 1 zero_lt_one
  have ht := x.tree.scale (inv_pos.mpr hn').le
  rw [inv_mul_cancel₀ hn'.ne'] at ht
  refine ⟨_,_,x.disj,ht,?_⟩
  intro k hk
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hn'),
    inv_mul_le_iff₀ hn']
  have hq : (g.q k (x.I.biUnion A) : ℝ) ≤ g.N := by exact_mod_cast g.bdd k (x.I.biUnion A)
  linarith [(div_lt_iff₀ hd).mp hn,x.control k hk,mul_le_mul_of_nonneg_left hq hb]

end

/-! ## Energy of a four-way average -/

section

/-- Four-way variance with the two orthogonal contrasts retained. -/
theorem variance (a b c d : 𝕜) :
    ‖(a+b+(c+d))/4‖^2 + (‖a-b‖^2+‖c-d‖^2)/8 ≤
      (‖a‖^2+‖b‖^2+(‖c‖^2+‖d‖^2))/4 := by
  rw [norm_div, RCLike.norm_ofNat]
  linarith only [parallelogram_law_with_norm 𝕜 a b, parallelogram_law_with_norm 𝕜 c d,
    parallelogram_law_with_norm 𝕜 (a+b) (c+d), sq_nonneg ‖a+b-(c+d)‖]

theorem energy_join {a b c d p q r s u v w z : 𝕜}
    (h₁ : ‖u‖ + ‖a‖^2 + ‖p‖^2 ≤ 2) (h₂ : ‖v‖ + ‖b‖^2 + ‖q‖^2 ≤ 2)
    (h₃ : ‖w‖ + ‖c‖^2 + ‖r‖^2 ≤ 2) (h₄ : ‖z‖ + ‖d‖^2 + ‖s‖^2 ≤ 2) :
    ‖(u+v+(w+z))/4 + (a-b)*(r-s)/4‖ + ‖(a+b+(c+d))/4‖^2 +
      ‖(p+q+(r+s))/4‖^2 ≤ 2 := by
  have h₀ := norm_add_le ((u+v+(w+z))/4) ((a-b)*(r-s)/4)
  rw [norm_div, norm_div, RCLike.norm_ofNat, norm_mul] at h₀
  linarith only [h₀,h₁,h₂,h₃,h₄,norm_add_le (u+v) (w+z),norm_add_le u v,norm_add_le w z,
    variance a b c d,variance p q r s,sq_nonneg ‖c-d‖,sq_nonneg ‖p-q‖,
    sq_nonneg (‖a-b‖-‖r-s‖)]

abbrev Mean (𝕜 : Type) [RCLike 𝕜] := V 𝕜 →ₗ[𝕜] 𝕜

def average {E : Type} [AddCommMonoid E] [Module 𝕜 E] (a b c d : E →ₗ[𝕜] 𝕜) :
    E →ₗ[𝕜] 𝕜 := (4:𝕜)⁻¹ • (a+b+(c+d))

theorem average_apply {E : Type} [AddCommMonoid E] [Module 𝕜 E] (a b c d : E →ₗ[𝕜] 𝕜) (x : E) :
    average a b c d x = (a x + b x + (c x + d x))/4 := by
  simp [average, div_eq_inv_mul, mul_add]

def Energy (m : Mean 𝕜) (F : Form 𝕜) : Prop :=
  ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F (atom x y)‖ + ‖m x‖^2 + ‖m y‖^2 ≤ 2

def coupling (a b c d : Mean 𝕜) : Form 𝕜 := (4:𝕜)⁻¹ • pairForm (a-b) (c-d)

theorem coupling_atom (a b c d : Mean 𝕜) (x y : V 𝕜) :
    coupling a b c d (atom x y) = (a x - b x) * (c y - d y) / 4 := by
  simp only [coupling, LinearMap.smul_apply, smul_eq_mul, pairForm_atom,
    LinearMap.sub_apply, div_eq_inv_mul]

variable {a b c d : Mean 𝕜} {F G H J : Form 𝕜}

theorem Energy.combine (e₁ : Energy a F) (e₂ : Energy b G)
    (e₃ : Energy c H) (e₄ : Energy d J) :
    Energy (average a b c d) (average F G H J + coupling a b c d) := by
  intro x y hx hy
  rw [LinearMap.add_apply, average_apply, coupling_atom, average_apply, average_apply]
  exact energy_join (e₁ x y hx hy) (e₂ x y hx hy) (e₃ x y hx hy) (e₄ x y hx hy)

end

/-! ## The projective dual estimate -/

section

variable {B : Bil 𝕜} {a : Mean 𝕜} {F : Form 𝕜}

theorem Limited.prod (h : Limited B 2) (x y : V 𝕜) :
    ‖B x y‖ ≤ 2 * (‖x‖ * ‖y‖) := by
  by_cases ex : x = 0
  · simp [ex]
  by_cases ey : y = 0
  · simp [ey]
  have hn (v : V 𝕜) (hv : v ≠ 0) : ‖(‖v‖ : 𝕜)⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hh := h _ _ (hn x ex) (hn y ey)
  rw [map_smul B,LinearMap.smul_apply,map_smul,norm_smul,norm_smul,norm_inv,norm_inv,
    RCLike.norm_ofReal,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (norm_nonneg _),inv_mul_le_iff₀ (norm_pos_iff.mpr ex),
    inv_mul_le_iff₀ (norm_pos_iff.mpr ey)] at hh
  exact hh.trans_eq (by ring)

theorem Energy.bound (h : Energy a F) (z : W 𝕜) : ‖F z‖ ≤ 2 * ‖z‖ := by
  have hb : Limited (atom.compr₂ F) 2 := by
    intro x y hx hy
    change ‖F (atom x y)‖ ≤ _
    linarith [h x y hx hy,sq_nonneg ‖a x‖,sq_nonneg ‖a y‖]
  let f := PiTensorProduct.lift.symm F
  have hc : ∀ m, ‖f m‖ ≤ 2 * ∏ i, ‖m i‖ := by
    intro m
    change ‖F (PiTensorProduct.tprod 𝕜 m)‖ ≤ _
    rw [← atom_eq, Fin.prod_univ_two]
    exact hb.prod (m 0) (m 1)
  have he := PiTensorProduct.norm_eval_le_projectiveSeminorm (f.mkContinuous 2 hc) z
  have hh : ‖f.mkContinuous 2 hc‖ ≤ 2 :=
    MultilinearMap.mkContinuous_norm_le _ (by norm_num) _
  have ef : PiTensorProduct.lift f = F := PiTensorProduct.lift.apply_symm_apply F
  rw [← ef]
  exact he.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

end

/-! ## Locality and cancellation -/

section

def Resident (z : W 𝕜) (s : Finset ℕ) : Prop :=
  ∀ L : Form 𝕜, (∀ x y, On x s → On y s → L (atom x y) = 0) → L z = 0

theorem Tree.resident {A : Blocks} {h : ℝ} {I : Finset ℕ} {z : W 𝕜}
    (hz : Tree A I h z) (ha : Separate A) : Resident z (I.biUnion A) := by
  intro L hl
  have e : ‖L z‖ ≤ h*0 :=
    hz.cost ha L 0 (fun x y r => by simp [hl x y r.ox r.oy])
  simpa using e

def Flat (x : V 𝕜) (s : Finset ℕ) : Prop := ∃ a, ∀ i ∈ s, x i = a

def Preserves (m : Mean 𝕜) (s : Finset ℕ) : Prop :=
  ∀ x : V 𝕜, ∀ a, (∀ i ∈ s, x i = a) → m x = a

def Center (F : Form 𝕜) (s : Finset ℕ) : Prop :=
  ∀ x y, Flat x s ∨ Flat y s → F (atom x y) = 0

variable {s t u v : Finset ℕ} {x y : V 𝕜} {z : W 𝕜}
  {a b c d : Mean 𝕜} {F G H J : Form 𝕜}

theorem Flat.sub (h : Flat x s) (ht : t ⊆ s) : Flat x t := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun i hi => ha i (ht hi)⟩

theorem Preserves.zero (p : Preserves a s) (h : Vanish x s) : a x = 0 := p x 0 h

theorem Preserves.combine (pa : Preserves a s) (pb : Preserves b t)
    (pc : Preserves c u) (pd : Preserves d v) :
    Preserves (average a b c d) (s∪t∪(u∪v)) := by
  intro x e he
  rw [average_apply, pa x e (fun i hi => he i (mem_union_left _ (mem_union_left _ hi))),
    pb x e (fun i hi => he i (mem_union_left _ (mem_union_right _ hi))),
    pc x e (fun i hi => he i (mem_union_right _ (mem_union_left _ hi))),
    pd x e (fun i hi => he i (mem_union_right _ (mem_union_right _ hi)))]
  ring

theorem Center.off (hc : Center F s) (hz : Resident z t) (hd : Disjoint s t) : F z = 0 :=
  hz F (fun x y hx _ => hc x y (.inl ⟨0,hx.vanish hd.symm⟩))

theorem Center.sub (hc : Center F s) (hs : s ⊆ t) (h : Flat x t ∨ Flat y t) :
    F (atom x y) = 0 := hc x y (h.imp (·.sub hs) (·.sub hs))

theorem Preserves.diff (pa : Preserves a s) (pb : Preserves b t) (h : Flat x (s∪t)) :
    a x - b x = 0 := by
  obtain ⟨e,he⟩ := h
  rw [pa x e (fun i hi => he _ (mem_union_left _ hi)),
    pb x e (fun i hi => he _ (mem_union_right _ hi)), sub_self]

theorem Center.combine (e₁ : Center F s) (e₂ : Center G t) (e₃ : Center H u) (e₄ : Center J v)
    (pa : Preserves a s) (pb : Preserves b t) (pc : Preserves c u) (pd : Preserves d v) :
    Center (average F G H J + coupling a b c d) (s∪t∪(u∪v)) := by
  intro x y h
  rw [LinearMap.add_apply, average_apply, coupling_atom,
    e₁.sub (subset_union_left.trans subset_union_left) h,
    e₂.sub (subset_union_right.trans subset_union_left) h,
    e₃.sub (subset_union_left.trans subset_union_right) h,
    e₄.sub (subset_union_right.trans subset_union_right) h]
  rcases h with hx|hy
  · simp [pa.diff pb (hx.sub subset_union_left)]
  · simp [pc.diff pd (hy.sub subset_union_right)]

theorem coupling_off (pa : Preserves a s) (pb : Preserves b t)
    (pc : Preserves c u) (pd : Preserves d v) {f : Finset ℕ} (hz : Resident z f)
    (hd : Disjoint f (s∪t) ∨ Disjoint f (u∪v)) : coupling a b c d z = 0 := by
  apply hz
  intro x y hx hy
  rw [coupling_atom]
  rcases hd with hd|hd
  · simp [pa.diff pb (x := x) ⟨0,hx.vanish hd⟩]
  · simp [pc.diff pd (x := y) ⟨0,hy.vanish hd⟩]

end

/-! ## The dual witness at a node -/

section

structure Witness (s : Finset ℕ) (z : W 𝕜) (h : ℝ) (a : Mean 𝕜) (F : Form 𝕜) : Prop where
  mean : Preserves a s
  ctr : Center F s
  energy : Energy a F
  value : F z = (h:𝕜)

variable {s t u v : Finset ℕ} {a b c d : Mean 𝕜} {F G H J : Form 𝕜}
  {x y z w : W 𝕜} {h : ℝ}

theorem plus_side (p : Disjoint s t) : ∀ i ∈ s, (contrast s t : V 𝕜) i = 1 := by
  intro i hi
  simp [contrast_apply,hi,disjoint_left.mp p hi]

theorem minus_side (p : Disjoint s t) : ∀ i ∈ t, (contrast s t : V 𝕜) i = -1 := by
  intro i hi
  simp [contrast_apply,hi,disjoint_right.mp p hi]

theorem root_value (p : Split s t u v) (hx : Witness s x h a F)
    (hy : Witness t y h b G) (hz : Witness u z h c H) (hw : Witness v w h d J) :
    (average F G H J + coupling a b c d) (atom (contrast s t) (contrast u v)) = 1 := by
  rw [LinearMap.add_apply,average_apply,coupling_atom,
    hx.ctr _ _ (.inl ⟨1,plus_side p.ab⟩),hy.ctr _ _ (.inl ⟨-1,minus_side p.ab⟩),
    hz.ctr _ _ (.inr ⟨1,plus_side p.cd⟩),hw.ctr _ _ (.inr ⟨-1,minus_side p.cd⟩),
    hx.mean _ _ (plus_side p.ab),hy.mean _ _ (minus_side p.ab),
    hz.mean _ _ (plus_side p.cd),hw.mean _ _ (minus_side p.cd)]
  ring

set_option maxHeartbeats 800000 in
theorem children_value (p : Split s t u v) (rx : Resident x s) (ry : Resident y t)
    (rz : Resident z u) (rw' : Resident w v) (hx : Witness s x h a F)
    (hy : Witness t y h b G) (hz : Witness u z h c H) (hw : Witness v w h d J) :
    (average F G H J + coupling a b c d) (x+y+(z+w)) = (h : 𝕜) := by
  obtain ⟨st₁,st₂⟩ := disjoint_union_left.mp p.both
  obtain ⟨uv₁,uv₂⟩ := disjoint_union_left.mp p.both.symm
  obtain ⟨su,sv⟩ := disjoint_union_right.mp st₁
  obtain ⟨tu,tv⟩ := disjoint_union_right.mp st₂
  have cx := coupling_off hx.mean hy.mean hz.mean hw.mean rx (.inr st₁)
  have cy := coupling_off hx.mean hy.mean hz.mean hw.mean ry (.inr st₂)
  have cz := coupling_off hx.mean hy.mean hz.mean hw.mean rz (.inl uv₁)
  have cw := coupling_off hx.mean hy.mean hz.mean hw.mean rw' (.inl uv₂)
  simp only [LinearMap.add_apply,average_apply,map_add,cx,cy,cz,cw,
    hx.value,hy.value,hz.value,hw.value,
    hx.ctr.off ry p.ab,hx.ctr.off rz su,hx.ctr.off rw' sv,
    hy.ctr.off rx p.ab.symm,hy.ctr.off rz tu,hy.ctr.off rw' tv,
    hz.ctr.off rx su.symm,hz.ctr.off ry tu.symm,hz.ctr.off rw' p.cd,
    hw.ctr.off rx sv.symm,hw.ctr.off ry tv.symm,hw.ctr.off rz p.cd.symm]
  ring

theorem Witness.join (p : Split s t u v) (rx : Resident x s) (ry : Resident y t)
    (rz : Resident z u) (rw' : Resident w v) (hx : Witness s x h a F)
    (hy : Witness t y h b G) (hz : Witness u z h c H) (hw : Witness v w h d J)
    (r : ℝ) : Witness (s∪t∪(u∪v))
      (x+y+(z+w)+(r:𝕜) • atom (contrast s t) (contrast u v))
      (h+r) (average a b c d) (average F G H J + coupling a b c d) where
  mean := hx.mean.combine hy.mean hz.mean hw.mean
  ctr := hx.ctr.combine hy.ctr hz.ctr hw.ctr hx.mean hy.mean hz.mean hw.mean
  energy := hx.energy.combine hy.energy hz.energy hw.energy
  value := by
    rw [map_add,map_smul,children_value p rx ry rz rw' hx hy hz hw,
      root_value p hx hy hz hw,smul_eq_mul,mul_one,RCLike.ofReal_add]

end

/-! ## The lower estimate -/

section

def singletons : Blocks := fun i => {i}

theorem separate_singletons : Separate singletons := by
  intro i j h
  simpa [singletons] using h

def coordinate (i : ℕ) : Mean 𝕜 where
  toFun f := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinate_witness (i : ℕ) : Witness {i} 0 0 (coordinate (𝕜 := 𝕜) i) 0 := by
  refine ⟨fun x a ha => ha i (mem_singleton_self _),fun x y _ => rfl,?_,by simp⟩
  intro x y hx hy
  have h₁ := (ev_bound x i).trans hx
  have h₂ := (ev_bound y i).trans hy
  change ‖(0:𝕜)‖ + ‖x i‖^2 + ‖y i‖^2 ≤ 2
  rw [norm_zero]
  nlinarith [norm_nonneg (x i),norm_nonneg (y i)]

theorem Tree.witness {I : Finset ℕ} {h : ℝ} {z : W 𝕜}
    (ht : Tree singletons I h z) :
    ∃ a F, Witness (I.biUnion singletons) z h a F := by
  induction ht with
  | leaf i =>
    rw [singleton_biUnion]
    exact ⟨_,_,coordinate_witness i⟩
  | @join a b c d h r x y z w p _ ha hb hc hd ia ib ic id =>
    obtain ⟨_,_,e₁⟩ := ia
    obtain ⟨_,_,e₂⟩ := ib
    obtain ⟨_,_,e₃⟩ := ic
    obtain ⟨_,_,e₄⟩ := id
    have hs := separate_singletons
    simp only [union_biUnion]
    exact ⟨_,_,Witness.join (p.lift hs) (ha.resident hs) (hb.resident hs)
      (hc.resident hs) (hd.resident hs) e₁ e₂ e₃ e₄ r⟩

theorem Tree.lower {I : Finset ℕ} {h : ℝ} {z : W 𝕜}
    (ht : Tree singletons I h z) : h ≤ 2 * ‖z‖ := by
  obtain ⟨a,F,e⟩ := ht.witness
  have he := e.energy.bound z
  rwa [e.value,RCLike.norm_ofReal,abs_of_nonneg ht.nn] at he

end

/-! ## Passage to the completed space -/

section

variable {K : Type} [MetricSpace K] [CompactSpace K] [Countable K]

def pullback (T : W 𝕜 →L[𝕜] C(K,𝕜)) : Family 𝕜 K := by
  let _ : SeminormedAddCommGroup (W 𝕜) := PiTensorProduct.instSeminormedAddCommGroup
  let _ : NormedSpace 𝕜 (W 𝕜) := PiTensorProduct.instNormedSpace
  refine ⟨fun k => ((ContinuousMap.evalCLM 𝕜 k).comp T).toLinearMap,
    fun z => (T z).continuous, ‖T‖, norm_nonneg _, ?_⟩
  intro k x y hx hy
  have hxy := (norm_atom x y).trans (mul_le_one₀ hx (norm_nonneg _) hy)
  exact ((T (atom x y)).norm_coe_le_norm k).trans (T.unit_le_opNorm _ hxy)

theorem obstruction (T : W 𝕜 →L[𝕜] C(K,𝕜)) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, ‖z‖ ≤ C * ‖T z‖) : False := by
  let ε := 1 / (2*C+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨I,z,_,ht,hz⟩ := quiet_everywhere (pullback T) singletons separate_singletons ∅ ε he
  have heq : ε * (2*C+1) = 1 := div_mul_cancel₀ _ (by positivity)
  have hk : ‖T z‖ ≤ ε := ((T z).norm_le he.le).mpr fun k => hz k (Set.mem_univ k)
  linarith [ht.lower,h z,mul_le_mul_of_nonneg_left hk hc]

theorem noEmbedding (F : Submodule 𝕜 C(K, 𝕜)) : IsEmpty (ProjectiveSquare 𝕜 ≃L[𝕜] F) := by
  refine ⟨fun e => ?_⟩
  let _ : SeminormedAddCommGroup (W 𝕜) := PiTensorProduct.instSeminormedAddCommGroup
  let _ : NormedSpace 𝕜 (W 𝕜) := PiTensorProduct.instNormedSpace
  let T : W 𝕜 →L[𝕜] C(K,𝕜) :=
    F.subtypeL.comp (e.toContinuousLinearMap.comp UniformSpace.Completion.toComplL)
  apply obstruction T (norm_nonneg e.symm.toContinuousLinearMap)
  intro z
  have h := e.symm.toContinuousLinearMap.le_opNorm (e (z : ProjectiveSquare 𝕜))
  change ‖e.symm (e (z : ProjectiveSquare 𝕜))‖ ≤ _ at h
  rw [e.symm_apply_apply,UniformSpace.Completion.norm_coe] at h
  exact h

end

end SquareObstruction

end

theorem OMA.solution : type_of% @OMA.S_mo_168930.main := by
  intro 𝕜 inst K d c k F
  exact SquareObstruction.noEmbedding F
