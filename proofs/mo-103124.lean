import OMAStatements.S_mo_103124
import Mathlib

-- Credit: @pankajarm

namespace X154W3
open OMA.S_mo_103124

section Generic
variable {W : Type} {G M : SimpleGraph W}

def Seg (G M : SimpleGraph W) (o n : ℕ) (p : ℕ → W) : Prop :=
  ∀ i < n, G.Adj (p i) (p (i + 1)) ∧ (M.Adj (p i) (p (i + 1)) ↔ (o + i) % 2 = 1)

def InjN (n : ℕ) (p : ℕ → W) : Prop := ∀ i ≤ n, ∀ j ≤ n, p i = p j → i = j

def GP (G M : SimpleGraph W) (n : ℕ) (p : ℕ → W) : Prop :=
  Seg G M 0 n p ∧ InjN n p ∧ p 0 ∈ unmatchedVertices M

def cat (m : ℕ) (q r : ℕ → W) (i : ℕ) : W := if i ≤ m then q i else r (i - m)

lemma seg_mono {o n n' : ℕ} {p : ℕ → W} (h : Seg G M o n p) (hn : n' ≤ n) :
    Seg G M o n' p := fun i hi => h i (by omega)

lemma seg_congr {o o' n : ℕ} {p : ℕ → W} (h : Seg G M o n p) (ho : o % 2 = o' % 2) :
    Seg G M o' n p := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  refine ⟨h1, h2.trans ?_⟩
  omega

lemma seg_shift {o n t : ℕ} {p : ℕ → W} (h : Seg G M o n p) (ht : t ≤ n) :
    Seg G M (o + t) (n - t) (fun i => p (t + i)) := by
  intro i hi
  obtain ⟨h1, h2⟩ := h (t + i) (by omega)
  refine ⟨by simpa [Nat.add_assoc] using h1, ?_⟩
  show M.Adj (p (t + i)) (p (t + (i + 1))) ↔ _
  rw [show t + (i + 1) = t + i + 1 by omega, h2]
  constructor <;> intro hh <;> omega

lemma seg_rev {N o j l : ℕ} {p : ℕ → W} (h : Seg G M 0 N p) (hjl : j ≤ l) (hl : l ≤ N)
    (ho : (o + l) % 2 = 1) : Seg G M o (l - j) (fun i => p (l - i)) := by
  intro i hi
  obtain ⟨h1, h2⟩ := h (l - i - 1) (by omega)
  have e : l - i - 1 + 1 = l - i := by omega
  rw [e] at h1 h2
  refine ⟨by simpa [show l - (i + 1) = l - i - 1 by omega] using h1.symm, ?_⟩
  show M.Adj (p (l - i)) (p (l - (i + 1))) ↔ _
  rw [show l - (i + 1) = l - i - 1 by omega, M.adj_comm, h2]
  constructor <;> intro hh <;> omega

lemma seg_cat {o m m' : ℕ} {q r : ℕ → W} (hq : Seg G M o m q) (hr : Seg G M (o + m) m' r)
    (h0 : q m = r 0) : Seg G M o (m + m') (cat m q r) := by
  intro i hi
  by_cases him : i < m
  · have := hq i him
    simp only [cat, if_pos (show i ≤ m by omega), if_pos (show i + 1 ≤ m by omega)]
    exact this
  · obtain ⟨h1, h2⟩ := hr (i - m) (by omega)
    have e1 : i - m + 1 = i + 1 - m := by omega
    rw [e1] at h1 h2
    have e2 : (o + m + (i - m)) = o + i := by omega
    rw [e2] at h2
    simp only [cat, if_neg (show ¬ i + 1 ≤ m by omega)]
    by_cases him' : i = m
    · subst him'
      simp only [le_refl, if_true, h0]
      simp only [Nat.sub_self] at h1 h2
      exact ⟨h1, h2⟩
    · simp only [if_neg (show ¬ i ≤ m by omega)]
      exact ⟨h1, h2⟩

lemma injN_mono {n t : ℕ} {p : ℕ → W} (h : InjN n p) (ht : t ≤ n) : InjN t p :=
  fun i hi j hj e => h i (by omega) j (by omega) e

lemma injN_cat {m m' : ℕ} {q r : ℕ → W} (hq : InjN m q) (hr : InjN m' r)
    (hd : ∀ i ≤ m, ∀ j, 1 ≤ j → j ≤ m' → q i ≠ r j) : InjN (m + m') (cat m q r) := by
  intro i hi j hj e
  simp only [cat] at e
  split_ifs at e with h1 h2 h2
  · exact hq i h1 j h2 e
  · exact absurd e (hd i h1 (j - m) (by omega) (by omega))
  · exact absurd e.symm (hd j h2 (i - m) (by omega) (by omega))
  · have := hr (i - m) (by omega) (j - m) (by omega) e
    omega

lemma gp_mono {n t : ℕ} {p : ℕ → W} (h : GP G M n p) (ht : t ≤ n) : GP G M t p :=
  ⟨seg_mono h.1 ht, injN_mono h.2.1 ht, h.2.2⟩

lemma gp_cat {m m' : ℕ} {q r : ℕ → W} (hq : GP G M m q) (hr : Seg G M m m' r)
    (h0 : q m = r 0) (hri : InjN m' r)
    (hd : ∀ i ≤ m, ∀ j, 1 ≤ j → j ≤ m' → q i ≠ r j) : GP G M (m + m') (cat m q r) := by
  refine ⟨seg_cat hq.1 (by simpa using hr) h0, injN_cat hq.2.1 hri hd, ?_⟩
  simpa [cat] using hq.2.2

lemma cat_le {m : ℕ} {q r : ℕ → W} {i : ℕ} (h : i ≤ m) : cat m q r i = q i := by
  simp [cat, h]

lemma cat_gt {m : ℕ} {q r : ℕ → W} {i : ℕ} (h : m < i) : cat m q r i = r (i - m) := by
  simp [cat, show ¬ i ≤ m by omega]

lemma cat_end {m m' : ℕ} {q r : ℕ → W} (h0 : q m = r 0) :
    cat m q r (m + m') = r m' := by
  by_cases h : m' = 0
  · subst h; simp [cat, h0]
  · rw [cat_gt (by omega)]; congr 1; omega

/-- partner argument -/
lemma gp_partner (hN : ∀ x y z : W, M.Adj x y → M.Adj x z → y = z) {m : ℕ} {q : ℕ → W}
    (hq : GP G M m q) (hm : m % 2 = 1) {x : W} (hx : M.Adj x (q m)) :
    ∀ i ≤ m, q i ≠ x := by
  intro i hi hqi
  obtain ⟨hs, hinj, h0⟩ := hq
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact h0 _ (hqi ▸ hx)
  by_cases him : i = m
  · subst him; exact hx.ne hqi.symm
  by_cases him1 : i + 1 = m
  · have := (hs i (by omega)).2
    rw [hqi, him1] at this
    have := this.1 hx
    omega
  -- interior: 1 ≤ i ≤ m - 2
  rcases Nat.even_or_odd i with he | ho
  · -- edge i-1 is an M edge
    obtain ⟨_, h2⟩ := hs (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega, hqi] at h2
    have ha : M.Adj (q (i - 1)) x := h2.2 (by rcases he with ⟨c, hc⟩; omega)
    have := hN x _ _ ha.symm hx
    have := hinj _ (by omega) _ le_rfl this
    omega
  · obtain ⟨_, h2⟩ := hs i (by omega)
    rw [hqi] at h2
    have ha : M.Adj x (q (i + 1)) := h2.2 (by rcases ho with ⟨c, hc⟩; omega)
    have := hN x _ _ ha hx
    have := hinj _ (by omega) _ le_rfl this
    omega

end Generic


section Contract
variable {V : Type} {B : Set V}

open Classical in
noncomputable def pr (B : Set V) (x : V) : ContractVert V B :=
  if h : x ∈ B then none else some ⟨x, h⟩

lemma pr_mem {x : V} (h : x ∈ B) : pr B x = none := by simp [pr, h]
lemma pr_nmem {x : V} (h : x ∉ B) : pr B x = some ⟨x, h⟩ := by simp [pr, h]

lemma pr_inj {x y : V} (hx : x ∉ B) (e : pr B x = pr B y) : x = y := by
  by_cases hy : y ∈ B
  · rw [pr_nmem hx, pr_mem hy] at e; cases e
  · rw [pr_nmem hx, pr_nmem hy] at e
    simpa using e

lemma cadj_ss (H : SimpleGraph V) (a c : {u : V // u ∉ B}) :
    (contractGraph H B).Adj (some a) (some c) ↔ H.Adj a.1 c.1 := by
  simp only [contractGraph, SimpleGraph.fromRel_adj, contractRel]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro e
    cases e
    exact h.ne rfl

lemma cadj_sn (H : SimpleGraph V) (a : {u : V // u ∉ B}) :
    (contractGraph H B).Adj (some a) none ↔ ∃ b ∈ B, H.Adj a.1 b := by
  simp only [contractGraph, SimpleGraph.fromRel_adj, contractRel]
  constructor
  · rintro ⟨_, h | ⟨b, hb, h⟩⟩
    · exact h
    · exact ⟨b, hb, h.symm⟩
  · intro h
    exact ⟨by simp, Or.inl h⟩

lemma cadj_nn (H : SimpleGraph V) : ¬ (contractGraph H B).Adj none none := by
  simp [contractGraph]

lemma cadj_pr (H : SimpleGraph V) {x y : V} (hx : x ∉ B) (hy : y ∉ B) :
    (contractGraph H B).Adj (pr B x) (pr B y) ↔ H.Adj x y := by
  rw [pr_nmem hx, pr_nmem hy, cadj_ss]

lemma cadj_prm (H : SimpleGraph V) {x y : V} (hx : x ∉ B) (hy : y ∈ B) :
    (contractGraph H B).Adj (pr B x) (pr B y) ↔ ∃ b ∈ B, H.Adj x b := by
  rw [pr_nmem hx, pr_mem hy, cadj_sn]

variable {G M : SimpleGraph V}

lemma edge_lift1 {x y : V} (hx : x ∉ B) (hxy : G.Adj x y)
    (hc : y ∈ B → ∀ b ∈ B, M.Adj x b → y = b) :
    (contractGraph G B).Adj (pr B x) (pr B y) ∧
      ((contractGraph M B).Adj (pr B x) (pr B y) ↔ M.Adj x y) := by
  by_cases hy : y ∈ B
  · rw [cadj_prm _ hx hy, cadj_prm _ hx hy]
    refine ⟨⟨y, hy, hxy⟩, ?_, fun h => ⟨y, hy, h⟩⟩
    rintro ⟨b, hb, h⟩
    rw [hc hy b hb h]; exact h
  · rw [cadj_pr _ hx hy, cadj_pr _ hx hy]
    exact ⟨hxy, Iff.rfl⟩

lemma edge_lift {x y : V} (hxy : G.Adj x y) (hne : x ∉ B ∨ y ∉ B)
    (hc1 : x ∈ B → ∀ b ∈ B, M.Adj y b → x = b)
    (hc2 : y ∈ B → ∀ b ∈ B, M.Adj x b → y = b) :
    (contractGraph G B).Adj (pr B x) (pr B y) ∧
      ((contractGraph M B).Adj (pr B x) (pr B y) ↔ M.Adj x y) := by
  rcases hne with hx | hy
  · exact edge_lift1 hx hxy hc2
  · obtain ⟨h1, h2⟩ := edge_lift1 hy hxy.symm hc1
    exact ⟨h1.symm, by rw [SimpleGraph.adj_comm, h2, M.adj_comm]⟩

lemma seg_lift {o n : ℕ} {p : ℕ → V} (h : Seg G M o n p)
    (hne : ∀ i < n, p i ∉ B ∨ p (i + 1) ∉ B)
    (hc1 : ∀ i < n, p i ∈ B → ∀ b ∈ B, M.Adj (p (i + 1)) b → p i = b)
    (hc2 : ∀ i < n, p (i + 1) ∈ B → ∀ b ∈ B, M.Adj (p i) b → p (i + 1) = b) :
    Seg (contractGraph G B) (contractGraph M B) o n (fun i => pr B (p i)) := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  obtain ⟨e1, e2⟩ := edge_lift h1 (hne i hi) (hc1 i hi) (hc2 i hi)
  exact ⟨e1, e2.trans h2⟩

lemma injN_pr {n : ℕ} {p : ℕ → V} (h : InjN n p)
    (hB : ∀ i ≤ n, ∀ j ≤ n, p i ∈ B → p j ∈ B → i = j) :
    InjN n (fun i => pr B (p i)) := by
  intro i hi j hj e
  by_cases hpi : p i ∈ B
  · by_cases hpj : p j ∈ B
    · exact hB i hi j hj hpi hpj
    · exact h i hi j hj (pr_inj hpj e.symm).symm
  · exact h i hi j hj (pr_inj hpi e)

lemma injN_shift {n t : ℕ} {p : ℕ → W} (h : InjN n p) (ht : t ≤ n) :
    InjN (n - t) (fun i => p (t + i)) := by
  intro i hi j hj e
  have := h (t + i) (by omega) (t + j) (by omega) e
  omega

lemma injN_rev {N j l : ℕ} {p : ℕ → W} (h : InjN N p) (hl : l ≤ N) :
    InjN (l - j) (fun i => p (l - i)) := by
  intro i hi j' hj e
  have := h (l - i) (by omega) (l - j') (by omega) e
  omega

lemma unm_pr {x : V} (hx : x ∉ B) (hu : x ∈ unmatchedVertices M) :
    pr B x ∈ unmatchedVertices (contractGraph M B) := by
  intro y hy
  rcases y with _ | c
  · rw [pr_nmem hx, cadj_sn] at hy
    obtain ⟨b, _, h⟩ := hy
    exact hu b h
  · rw [pr_nmem hx, cadj_ss] at hy
    exact hu _ hy

/-- A flower for `B`, recorded by its stem. -/
structure Flower (G M : SimpleGraph V) (B : Set V) (k : ℕ) (s : ℕ → V) : Prop where
  gp : GP G M (2 * k) s
  top : s (2 * k) ∈ B
  low : ∀ i < 2 * k, s i ∉ B
  bm : ∀ b ∈ B, ∀ y, y ∉ B → M.Adj b y → 1 ≤ k ∧ y = s (2 * k - 1)
  bmt : 1 ≤ k → ∀ b ∈ B, ∃ y, M.Adj b y

def Cov (B : Set V) (n : ℕ) (p : ℕ → V) (k : ℕ) (s : ℕ → V) (m : ℕ)
    (q : ℕ → ContractVert V B) : Prop :=
  ∀ i ≤ m, (∃ a ≤ n, q i = pr B (p a)) ∨ (∃ a ≤ 2 * k, q i = pr B (s a))

variable (hM : ∀ u w₁ w₂ : V, M.Adj u w₁ → M.Adj u w₂ → w₁ = w₂)
include hM

lemma cmatch {k : ℕ} {s : ℕ → V} (fl : Flower G M B k s) :
    ∀ x y z : ContractVert V B, (contractGraph M B).Adj x y →
      (contractGraph M B).Adj x z → y = z := by
  intro x y z hy hz
  rcases x with _ | a
  · rcases y with _ | c
    · exact absurd hy (cadj_nn _)
    rcases z with _ | d
    · exact absurd hz (cadj_nn _)
    rw [SimpleGraph.adj_comm, cadj_sn] at hy hz
    obtain ⟨b, hb, hy⟩ := hy
    obtain ⟨b', hb', hz⟩ := hz
    have h1 := (fl.bm b hb c.1 c.2 hy.symm).2
    have h2 := (fl.bm b' hb' d.1 d.2 hz.symm).2
    congr 1
    exact Subtype.ext (h1.trans h2.symm)
  · rcases y with _ | c <;> rcases z with _ | d
    · rfl
    · rw [cadj_sn] at hy
      rw [cadj_ss] at hz
      obtain ⟨b, hb, hy⟩ := hy
      exact absurd (hM _ _ _ hz hy ▸ hb) d.2
    · rw [cadj_sn] at hz
      rw [cadj_ss] at hy
      obtain ⟨b, hb, hz⟩ := hz
      exact absurd (hM _ _ _ hy hz ▸ hb) c.2
    · rw [cadj_ss] at hy hz
      congr 1
      exact Subtype.ext (hM _ _ _ hy hz)

omit hM in
lemma stem_M {k : ℕ} {s : ℕ → V} (fl : Flower G M B k s) {a : ℕ} (ha : a < 2 * k)
    (hodd : a % 2 = 1) : M.Adj (s a) (s (a + 1)) :=
  ((fl.gp.1 a ha).2).2 (by simpa using hodd)

omit hM in
lemma stem_matched {k : ℕ} {s : ℕ → V} (fl : Flower G M B k s) {a : ℕ} (ha : 1 ≤ a)
    (ha2 : a ≤ 2 * k) : ∃ y, M.Adj (s a) y := by
  rcases Nat.even_or_odd a with ⟨c, hc⟩ | ⟨c, hc⟩
  · have := stem_M fl (a := a - 1) (by omega) (by omega)
    rw [show a - 1 + 1 = a by omega] at this
    exact ⟨_, this.symm⟩
  · exact ⟨_, stem_M fl (by omega) (by omega)⟩

/-- `M`-neighbours of flower vertices stay in the flower. -/
lemma stem_partner {k : ℕ} {s : ℕ → V} (fl : Flower G M B k s) {a : ℕ} (ha : a < 2 * k)
    {y : V} (hy : M.Adj (s a) y) : y ∈ B ∨ ∃ a' < 2 * k, y = s a' := by
  rcases Nat.even_or_odd a with ⟨c, hc⟩ | ⟨c, hc⟩
  · rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0; exact absurd hy (fl.gp.2.2 y)
    · have := stem_M fl (a := a - 1) (by omega) (by omega)
      rw [show a - 1 + 1 = a by omega] at this
      right; exact ⟨a - 1, by omega, hM _ _ _ hy this.symm⟩
  · have := stem_M fl (a := a) ha (by omega)
    rw [hM _ _ _ hy this]
    by_cases h : a + 1 = 2 * k
    · left; rw [h]; exact fl.top
    · right; exact ⟨a + 1, by omega, rfl⟩

lemma sigma_gp {k : ℕ} {s : ℕ → V} (fl : Flower G M B k s) {a : ℕ} (ha : a ≤ 2 * k) :
    GP (contractGraph G B) (contractGraph M B) a (fun i => pr B (s i)) := by
  have hseg : Seg (contractGraph G B) (contractGraph M B) 0 (2 * k) (fun i => pr B (s i)) := by
    apply seg_lift fl.gp.1
    · intro i hi; left; exact fl.low i hi
    · intro i hi h; exact absurd h (fl.low i hi)
    · intro i hi h b _ hb
      have hi' : i + 1 = 2 * k := by
        by_contra hne; exact fl.low (i + 1) (by omega) h
      have := stem_M fl (a := i) hi (by omega)
      exact hM _ _ _ this hb
  have hinj : InjN (2 * k) (fun i => pr B (s i)) := by
    apply injN_pr fl.gp.2.1
    intro i hi j hj h1 h2
    have : ¬ i < 2 * k := fun h => fl.low i h h1
    have : ¬ j < 2 * k := fun h => fl.low j h h2
    omega
  refine gp_mono ⟨hseg, hinj, ?_⟩ ha
  by_cases hk : k = 0
  · subst hk
    have h0 : s 0 ∈ B := by simpa using fl.top
    show pr B (s 0) ∈ _
    rw [pr_mem h0]
    intro y hy
    rcases y with _ | c
    · exact cadj_nn _ hy
    · rw [SimpleGraph.adj_comm, cadj_sn] at hy
      obtain ⟨b, hb, h⟩ := hy
      exact absurd (fl.bm b hb c.1 c.2 h.symm).1 (by omega)
  · exact unm_pr (fl.low 0 (by omega)) fl.gp.2.2

end Contract

section Core
variable {V : Type} {B : Set V} {G M : SimpleGraph V}

lemma pr_ne {x y : V} (h : x ≠ y) (hy : y ∉ B) : pr B x ≠ pr B y :=
  fun e => h (pr_inj hy e.symm).symm

def WP (G M : SimpleGraph V) (B : Set V) (n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : ℕ → V), Flower G M B k s → ∀ p : ℕ → V, GP G M n p →
    ∀ j < 2 * k, p n = s j → n % 2 ≠ j % 2 →
    ∃ (m : ℕ) (q : ℕ → ContractVert V B), GP (contractGraph G B) (contractGraph M B) m q ∧
      q m = pr B (s j) ∧ m % 2 = n % 2 ∧ Cov B n p k s m q

variable (hM : ∀ u w₁ w₂ : V, M.Adj u w₁ → M.Adj u w₂ → w₁ = w₂)
include hM

lemma catDown {k : ℕ} {s : ℕ → V} (fl : Flower G M B k s) {e l j : ℕ}
    {q : ℕ → ContractVert V B}
    (hq : GP (contractGraph G B) (contractGraph M B) e q) (he : q e = pr B (s l))
    (hjl : j ≤ l) (hl : l ≤ 2 * k) (hpar : (e + l) % 2 = 1)
    (hd : ∀ i ≤ e, ∀ a, j ≤ a → a < l → q i ≠ pr B (s a)) :
    GP (contractGraph G B) (contractGraph M B) (e + (l - j))
      (cat e q (fun i => pr B (s (l - i)))) ∧
    cat e q (fun i => pr B (s (l - i))) (e + (l - j)) = pr B (s j) := by
  have hσ := sigma_gp hM fl (le_refl _)
  refine ⟨gp_cat hq (seg_rev hσ.1 hjl hl hpar) (by simpa using he) (injN_rev hσ.2.1 hl) ?_, ?_⟩
  · intro i hi j' h1 h2
    exact hd i hi (l - j') (by omega) (by omega)
  · rw [cat_end (by simpa using he)]
    congr 2
    omega

omit hM in
lemma liftPrefix {k : ℕ} {s : ℕ → V} (fl : Flower G M B k s) {e : ℕ} {p : ℕ → V}
    (hp : GP G M e p) (hlt : ∀ i < e, p i ∉ B) (h0 : p 0 ∉ B)
    (hlast : ∀ i < e, p i ≠ s (2 * k - 1)) :
    GP (contractGraph G B) (contractGraph M B) e (fun i => pr B (p i)) := by
  refine ⟨seg_lift hp.1 (fun i hi => Or.inl (hlt i hi)) (fun i hi h => absurd h (hlt i hi)) ?_,
    injN_pr hp.2.1 ?_, unm_pr h0 hp.2.2⟩
  · intro i hi _ b hb hm
    exact absurd (fl.bm b hb (p i) (hlt i hi) hm.symm).2 (hlast i hi)
  · intro i hi j hj h1 h2
    have : ¬ i < e := fun h => hlt i h h1
    have : ¬ j < e := fun h => hlt j h h2
    omega

lemma liftLast {n : ℕ} (IH : ∀ t < n, WP G M B t) {k : ℕ} {s : ℕ → V}
    (fl : Flower G M B k s) {p : ℕ → V} (hp : GP G M n p)
    (hvB : p n ∉ B) (hvs : ∀ a < 2 * k, p n ≠ s a) :
    ∃ (m : ℕ) (q : ℕ → ContractVert V B), GP (contractGraph G B) (contractGraph M B) m q ∧
      q m = pr B (p n) ∧ m % 2 = n % 2 ∧ Cov B n p k s m q := by
  classical
  by_cases hex : ∃ t ≤ n, (p t ∈ B ∨ ∃ a < 2 * k, p t = s a)
  swap
  · push Not at hex
    refine ⟨n, fun i => pr B (p i), ⟨seg_lift hp.1 (fun i hi => Or.inl (hex i (by omega)).1)
      (fun i hi h => absurd h (hex i (by omega)).1)
      (fun i hi h => absurd h (hex (i + 1) (by omega)).1),
      injN_pr hp.2.1 (fun i hi _ _ h _ => absurd h (hex i hi).1),
      unm_pr (hex 0 (by omega)).1 hp.2.2⟩, rfl, rfl, fun i hi => Or.inl ⟨i, hi, rfl⟩⟩
  obtain ⟨t0, ht0n, ht0⟩ := hex
  obtain ⟨t, htF, htn, hgt⟩ : ∃ t, (p t ∈ B ∨ ∃ a < 2 * k, p t = s a) ∧ t ≤ n ∧
      ∀ t', t < t' → t' ≤ n → p t' ∉ B ∧ ∀ a < 2 * k, p t' ≠ s a := by
    refine ⟨Nat.findGreatest (fun t => p t ∈ B ∨ ∃ a < 2 * k, p t = s a) n,
      Nat.findGreatest_spec (P := fun t => p t ∈ B ∨ ∃ a < 2 * k, p t = s a) ht0n ht0,
      Nat.findGreatest_le n, ?_⟩
    intro t' h1 h2
    have := Nat.findGreatest_is_greatest h1 h2
    push Not at this
    exact this
  have htn' : t < n := by
    rcases lt_or_eq_of_le htn with h | h
    · exact h
    · exfalso
      rw [h] at htF
      rcases htF with h' | ⟨a, ha, h'⟩
      · exact hvB h'
      · exact hvs a ha h'
  have hF1 := hgt (t + 1) (by omega) (by omega)
  have hnm : ¬ M.Adj (p t) (p (t + 1)) := by
    intro hm
    rcases htF with h | ⟨a, ha, h⟩
    · obtain ⟨hk, hy⟩ := fl.bm _ h _ hF1.1 hm
      exact hF1.2 _ (by omega) hy
    · rw [h] at hm
      rcases stem_partner hM fl ha hm with h' | ⟨a', ha', h'⟩
      · exact hF1.1 h'
      · exact hF1.2 a' ha' h'
  have htpar : t % 2 = 0 := by
    have := (hp.1 t htn').2
    by_contra hc
    exact hnm (this.2 (by omega))
  have pre : ∃ (m' : ℕ) (q' : ℕ → ContractVert V B),
      GP (contractGraph G B) (contractGraph M B) m' q' ∧
      q' m' = pr B (p t) ∧ m' % 2 = t % 2 ∧ Cov B t p k s m' q' := by
    rcases htF with h | ⟨a, ha, h⟩
    · refine ⟨2 * k, fun i => pr B (s i), sigma_gp hM fl le_rfl, ?_, by omega,
        fun i hi => Or.inr ⟨i, hi, rfl⟩⟩
      simp only [pr_mem h, pr_mem fl.top]
    · by_cases hpa : a % 2 = t % 2
      · exact ⟨a, fun i => pr B (s i), sigma_gp hM fl ha.le, by rw [h], hpa,
          fun i hi => Or.inr ⟨i, by omega, rfl⟩⟩
      · obtain ⟨m', q', h1, h2, h3, h4⟩ :=
          IH t htn' k s fl p (gp_mono hp htn) a ha h (Ne.symm hpa)
        exact ⟨m', q', h1, by rw [h2, h], h3, h4⟩
  obtain ⟨m', q', hq', hq'e, hq'p, hq'c⟩ := pre
  have hr : Seg G M m' (n - t) (fun i => p (t + i)) :=
    seg_congr (seg_shift hp.1 htn) (by omega)
  have hrl : Seg (contractGraph G B) (contractGraph M B) m' (n - t)
      (fun i => pr B (p (t + i))) := by
    apply seg_lift hr
    · intro i hi
      right
      exact (hgt (t + (i + 1)) (by omega) (by omega)).1
    · intro i hi _ b hb hm
      have h2 := hgt (t + (i + 1)) (by omega) (by omega)
      obtain ⟨hk, hy⟩ := fl.bm b hb _ h2.1 hm.symm
      exact absurd hy (h2.2 _ (by omega))
    · intro i hi h
      exact absurd h (hgt (t + (i + 1)) (by omega) (by omega)).1
  have hri : InjN (n - t) (fun i => pr B (p (t + i))) := by
    apply injN_pr (injN_shift hp.2.1 htn)
    intro i hi j hj h1 h2
    by_contra hne
    rcases Nat.eq_zero_or_pos i with h | h
    · exact (hgt (t + j) (by omega) (by omega)).1 h2
    · exact (hgt (t + i) (by omega) (by omega)).1 h1
  refine ⟨m' + (n - t), cat m' q' (fun i => pr B (p (t + i))), gp_cat hq' hrl
    (by simpa using hq'e) hri ?_, ?_, by omega, ?_⟩
  · intro i hi j h1 h2 e
    have hg := hgt (t + j) (by omega) (by omega)
    rcases hq'c i hi with ⟨a, ha, ea⟩ | ⟨a, ha, ea⟩
    · rw [ea] at e
      have := hp.2.1 _ (by omega) _ (by omega) (pr_inj hg.1 e.symm)
      omega
    · rw [ea] at e
      have := pr_inj hg.1 e.symm
      rcases lt_or_eq_of_le ha with ha | ha
      · exact hg.2 a ha this
      · rw [ha] at this
        exact hg.1 (this ▸ fl.top)
  · rw [cat_end (by simpa using hq'e)]
    congr 2
    omega
  · intro i hi
    by_cases h : i ≤ m'
    · rw [cat_le h]
      rcases hq'c i h with ⟨a, ha, ea⟩ | e
      · exact Or.inl ⟨a, by omega, ea⟩
      · exact Or.inr e
    · rw [cat_gt (by omega)]
      exact Or.inl ⟨_, by omega, rfl⟩

end Core

section Core2
variable {V : Type} {B : Set V} {G M : SimpleGraph V}
variable (hM : ∀ u w₁ w₂ : V, M.Adj u w₁ → M.Adj u w₂ → w₁ = w₂)
include hM

lemma wstep {n : ℕ} (IH : ∀ t < n, WP G M B t) : WP G M B n := by
  classical
  intro k s fl p hp j hj hpj hpar
  have hk1 : 1 ≤ k := by omega
  have hN := cmatch hM fl
  have hσ := sigma_gp hM fl (le_refl (2 * k))
  by_cases hjo : j % 2 = 1
  · have hn0 : n ≠ 0 := by
      rintro rfl
      exact hp.2.2 (s (j + 1)) (by rw [hpj]; exact stem_M fl hj hjo)
    have hm1 : M.Adj (p (n - 1)) (p n) := by
      have := (hp.1 (n - 1) (by omega)).2
      rw [show n - 1 + 1 = n by omega] at this
      exact this.2 (by omega)
    have hpn1 : p (n - 1) = s (j + 1) := by
      rw [hpj] at hm1
      exact hM _ _ _ hm1.symm (stem_M fl hj hjo)
    by_cases hj1 : j + 1 < 2 * k
    · obtain ⟨m, q, hq, hqe, hqp, hqc⟩ := IH (n - 1) (by omega) k s fl p
        (gp_mono hp (by omega)) (j + 1) hj1 hpn1 (by omega)
      refine (fun (hh : _ ∧ _) => ?_) (catDown hM fl hq hqe (j := j) (by omega) (by omega) (by omega) ?_)
      · obtain ⟨g1, g2⟩ := hh
        refine ⟨_, _, g1, g2, by omega, ?_⟩
        intro i hi
        by_cases h : i ≤ m
        · rw [cat_le h]
          rcases hqc i h with ⟨a, ha, e⟩ | e
          · exact Or.inl ⟨a, by omega, e⟩
          · exact Or.inr e
        · rw [cat_gt (by omega)]
          exact Or.inr ⟨_, by omega, rfl⟩
      · intro i hi a h1 h2
        have ha : a = j := by omega
        subst ha
        refine gp_partner hN hq (by omega) ?_ i hi
        rw [hqe]
        exact ((hσ.1 a (by omega)).2).2 (by simpa using hjo)
    · have hj1' : j + 1 = 2 * k := by omega
      have hpB : p (n - 1) ∈ B := by rw [hpn1, hj1']; exact fl.top
      obtain ⟨e, heB, hemin, hele⟩ : ∃ e, p e ∈ B ∧ (∀ i < e, p i ∉ B) ∧ e ≤ n - 1 :=
        ⟨Nat.find (⟨_, hpB⟩ : ∃ e, p e ∈ B), Nat.find_spec (⟨_, hpB⟩ : ∃ e, p e ∈ B),
          fun i hi => Nat.find_min (⟨_, hpB⟩ : ∃ e, p e ∈ B) hi, Nat.find_min' _ hpB⟩
      have he0 : e ≠ 0 := by
        rintro rfl
        obtain ⟨y, hy⟩ := fl.bmt hk1 _ heB
        exact hp.2.2 y hy
      have hne : ∀ i < e, p i ≠ s (2 * k - 1) := by
        intro i hi h
        rw [show 2 * k - 1 = j by omega, ← hpj] at h
        have := hp.2.1 i (by omega) n le_rfl h
        omega
      have hepar : e % 2 = 1 := by
        have := (hp.1 (e - 1) (by omega)).2
        rw [show e - 1 + 1 = e by omega] at this
        by_contra hc
        have hm := this.2 (by omega)
        exact hne (e - 1) (by omega) (fl.bm _ heB _ (hemin _ (by omega)) hm.symm).2
      have hpre := liftPrefix fl (gp_mono hp (by omega : e ≤ n)) hemin (hemin 0 (by omega)) hne
      refine (fun (hh : _ ∧ _) => ?_) (catDown hM fl hpre (by simp only [pr_mem heB, pr_mem fl.top])
        (j := j) (l := 2 * k) (by omega) le_rfl (by omega) ?_)
      · obtain ⟨g1, g2⟩ := hh
        refine ⟨_, _, g1, g2, by omega, ?_⟩
        intro i hi
        by_cases h : i ≤ e
        · rw [cat_le h]; exact Or.inl ⟨i, by omega, rfl⟩
        · rw [cat_gt (by omega)]; exact Or.inr ⟨_, by omega, rfl⟩
      · intro i hi a h1 h2
        have ha : a = j := by omega
        subst ha
        refine pr_ne ?_ (fl.low a hj)
        rw [← hpj]
        intro h
        have := hp.2.1 i (by omega) n le_rfl h
        omega
  · have hnO : n % 2 = 1 := by omega
    have hex : ∃ u, p u ∈ B ∨ ∃ a, j ≤ a ∧ a < 2 * k ∧ p u = s a :=
      ⟨n, Or.inr ⟨j, le_rfl, hj, hpj⟩⟩
    obtain ⟨u, huS, hnotS, hun⟩ : ∃ u, (p u ∈ B ∨ ∃ a, j ≤ a ∧ a < 2 * k ∧ p u = s a) ∧
        (∀ i < u, p i ∉ B ∧ ∀ a, j ≤ a → a < 2 * k → p i ≠ s a) ∧ u ≤ n := by
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_,
        Nat.find_min' hex (Or.inr ⟨j, le_rfl, hj, hpj⟩)⟩
      intro i hi
      have := Nat.find_min hex hi
      push Not at this
      exact ⟨this.1, fun a h1 h2 => this.2 a h1 h2⟩
    have hne : ∀ i < u, p i ≠ s (2 * k - 1) := fun i hi =>
      (hnotS i hi).2 _ (by omega) (by omega)
    rcases huS with huB | ⟨l, hjl, hl, hul⟩
    · have hu0 : u ≠ 0 := by
        rintro rfl
        obtain ⟨y, hy⟩ := fl.bmt hk1 _ huB
        exact hp.2.2 y hy
      have hupar : u % 2 = 1 := by
        have := (hp.1 (u - 1) (by omega)).2
        rw [show u - 1 + 1 = u by omega] at this
        by_contra hc
        have hm := this.2 (by omega)
        exact hne (u - 1) (by omega) (fl.bm _ huB _ (hnotS _ (by omega)).1 hm.symm).2
      have hpre := liftPrefix fl (gp_mono hp hun) (fun i hi => (hnotS i hi).1)
        (hnotS 0 (by omega)).1 hne
      refine (fun (hh : _ ∧ _) => ?_) (catDown hM fl hpre (by simp only [pr_mem huB, pr_mem fl.top])
        (j := j) (l := 2 * k) (by omega) le_rfl (by omega) ?_)
      · obtain ⟨g1, g2⟩ := hh
        refine ⟨_, _, g1, g2, by omega, ?_⟩
        intro i hi
        by_cases h : i ≤ u
        · rw [cat_le h]; exact Or.inl ⟨i, by omega, rfl⟩
        · rw [cat_gt (by omega)]; exact Or.inr ⟨_, by omega, rfl⟩
      · intro i hi a h1 h2
        refine pr_ne ?_ (fl.low a h2)
        rcases lt_or_eq_of_le hi with hi | rfl
        · exact (hnotS i hi).2 a h1 h2
        · intro h
          exact fl.low a h2 (h ▸ huB)
    · have hlB : s l ∉ B := fl.low l hl
      by_cases hul2 : (u + l) % 2 = 1
      · have h0 : p 0 ∉ B := by
          rcases Nat.eq_zero_or_pos u with h | h
          · rw [← h, hul]; exact hlB
          · exact (hnotS 0 h).1
        have hpre := liftPrefix fl (gp_mono hp hun) (fun i hi => (hnotS i hi).1) h0 hne
        refine (fun (hh : _ ∧ _) => ?_) (catDown hM fl hpre (by simp only [hul]) hjl hl.le hul2 ?_)
        · obtain ⟨g1, g2⟩ := hh
          refine ⟨_, _, g1, g2, by omega, ?_⟩
          intro i hi
          by_cases h : i ≤ u
          · rw [cat_le h]; exact Or.inl ⟨i, by omega, rfl⟩
          · rw [cat_gt (by omega)]; exact Or.inr ⟨_, by omega, rfl⟩
        · intro i hi a h1 h2
          refine pr_ne ?_ (fl.low a (by omega))
          rcases lt_or_eq_of_le hi with hi | rfl
          · exact (hnotS i hi).2 a h1 (by omega)
          · rw [hul]
            intro h
            have := fl.gp.2.1 l (by omega) a (by omega) h
            omega
      · have hlj : l ≠ j := by
          rintro rfl
          rw [← hpj] at hul
          have := hp.2.1 u hun n le_rfl hul
          omega
        have hu0 : u ≠ 0 := by
          rintro rfl
          obtain ⟨y, hy⟩ := stem_matched fl (a := l) (by omega) (by omega)
          rw [← hul] at hy
          exact hp.2.2 y hy
        have huO : u % 2 = 1 := by
          by_contra hc
          have := (hp.1 (u - 1) (by omega)).2
          rw [show u - 1 + 1 = u by omega] at this
          have hm := this.2 (by omega)
          have hsl := stem_M fl (a := l - 1) (by omega) (by omega)
          rw [show l - 1 + 1 = l by omega] at hsl
          rw [hul] at hm
          have := hM _ _ _ hm.symm hsl.symm
          exact (hnotS (u - 1) (by omega)).2 (l - 1) (by omega) (by omega) this
        have hun' : u < n := by
          rcases lt_or_eq_of_le hun with h | h
          · exact h
          · exfalso
            apply hlj
            rw [h, hpj] at hul
            exact (fl.gp.2.1 j (by omega) l (by omega) hul).symm
        obtain ⟨k', hk'⟩ : ∃ k', 2 * k' = u + (2 * k - l) := ⟨(u + (2 * k - l)) / 2, by omega⟩
        have h00 : p u = s (l + 0) := by simpa using hul
        have hsseg : Seg G M u (2 * k - l) (fun i => s (l + i)) :=
          seg_congr (seg_shift fl.gp.1 hl.le) (by omega)
        have hdisj : ∀ i ≤ u, ∀ j', 1 ≤ j' → j' ≤ 2 * k - l → p i ≠ s (l + j') := by
          intro i hi j' h1 h2 e
          rcases lt_or_eq_of_le hi with hi | rfl
          · by_cases h : l + j' < 2 * k
            · exact (hnotS i hi).2 (l + j') (by omega) h e
            · exact (hnotS i hi).1 (by rw [e, show l + j' = 2 * k by omega]; exact fl.top)
          · rw [hul] at e
            have := fl.gp.2.1 l (by omega) (l + j') (by omega) e
            omega
        have fl' : Flower G M B k' (cat u p (fun i => s (l + i))) := by
          refine ⟨?_, ?_, ?_, ?_, fun _ => fl.bmt hk1⟩
          · rw [hk']
            exact gp_cat (gp_mono hp hun) hsseg h00 (injN_shift fl.gp.2.1 hl.le) hdisj
          · rw [hk', cat_end h00, show l + (2 * k - l) = 2 * k by omega]
            exact fl.top
          · intro i hi
            by_cases h : i ≤ u
            · rw [cat_le h]
              rcases lt_or_eq_of_le h with h | rfl
              · exact (hnotS i h).1
              · rw [hul]; exact hlB
            · rw [cat_gt (by omega)]
              exact fl.low _ (by omega)
          · intro b hb y hy hm
            obtain ⟨_, hy'⟩ := fl.bm b hb y hy hm
            refine ⟨by omega, ?_⟩
            rw [hy']
            by_cases h : 2 * k' - 1 ≤ u
            · rw [cat_le h, show 2 * k' - 1 = u by omega, hul, show l = 2 * k - 1 by omega]
            · rw [cat_gt (by omega)]
              congr 1
              omega
        have hvs' : ∀ a < 2 * k', p n ≠ cat u p (fun i => s (l + i)) a := by
          intro a ha e
          by_cases h : a ≤ u
          · rw [cat_le h] at e
            have := hp.2.1 n le_rfl a (by omega) e
            omega
          · rw [cat_gt (by omega), hpj] at e
            have := fl.gp.2.1 j (by omega) _ (by omega) e
            omega
        obtain ⟨m, q, hq, hqe, hqp, hqc⟩ := liftLast hM IH fl' hp (hpj ▸ fl.low j hj) hvs'
        refine ⟨m, q, hq, by rw [hqe, hpj], hqp, ?_⟩
        intro i hi
        rcases hqc i hi with h | ⟨a, ha, e⟩
        · exact Or.inl h
        · by_cases h : a ≤ u
          · rw [cat_le h] at e
            exact Or.inl ⟨a, by omega, e⟩
          · rw [cat_gt (by omega)] at e
            exact Or.inr ⟨l + (a - u), by omega, e⟩

lemma wall : ∀ n, WP G M B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact wstep hM ih

end Core2

section Final

def ext {W : Type} {n : ℕ} (f : Fin (n + 1) → W) (i : ℕ) : W := f ⟨min i n, by omega⟩

lemma ext_val {W : Type} {n i : ℕ} (f : Fin (n + 1) → W) (h : i ≤ n) :
    ext f i = f ⟨i, by omega⟩ := by
  simp [ext, Nat.min_eq_left h]

lemma gp_of_alt {W : Type} {G M : SimpleGraph W} {n : ℕ} {p : Fin (n + 1) → W}
    (h : IsAlternatingPath G M p) : GP G M n (ext p) := by
  obtain ⟨hinj, h0, hadj, hm⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [ext_val p (by omega), ext_val p (by omega)]
    exact ⟨hadj ⟨i, hi⟩, by simpa using hm ⟨i, hi⟩⟩
  · intro i hi j hj e
    rw [ext_val p hi, ext_val p hj] at e
    have := hinj e
    simpa using this
  · rw [ext_val p (Nat.zero_le _)]
    exact h0

lemma alt_of_gp {W : Type} {G M : SimpleGraph W} {m : ℕ} {q : ℕ → W} (h : GP G M m q) :
    IsAlternatingPath G M (fun i : Fin (m + 1) => q i.1) := by
  refine ⟨fun a b e => Fin.ext (h.2.1 a.1 (by omega) b.1 (by omega) e), h.2.2,
    fun i => (h.1 i.1 i.2).1, fun i => ?_⟩
  have := (h.1 i.1 i.2).2
  simpa using this

lemma flower_of_blossom {V : Type} {G M : SimpleGraph V}
    (hM : ∀ u w₁ w₂ : V, M.Adj u w₁ → M.Adj u w₂ → w₁ = w₂) {B : Set V}
    (hB : IsBlossom G M B) : ∃ k s, Flower G M B k s := by
  obtain ⟨k, r, hr, stem, cyc, hstem, hcinj, hc0, hBeq, hlow, hcadj, hcadj2, hcm, hcm2⟩ := hB
  have gp := gp_of_alt hstem
  have hmemB : ∀ x, x ∈ B ↔ ∃ j : Fin (2 * r + 1), cyc j = x := by
    intro x; rw [hBeq]; rfl
  have hs2k : ext stem (2 * k) = cyc ⟨0, by omega⟩ := by
    rw [ext_val _ le_rfl, hc0]
  have hcm' : ∀ j : Fin (2 * r + 1), 1 ≤ j.1 → ∃ z ∈ B, M.Adj (cyc j) z := by
    intro j hj
    rcases Nat.even_or_odd j.1 with ⟨c, hc⟩ | ⟨c, hc⟩
    · have := (hcm ⟨j.1 - 1, by omega⟩).2 (by simp only; omega)
      have e : cyc ⟨j.1 - 1 + 1, by omega⟩ = cyc j := congrArg cyc (Fin.ext (by simp; omega))
      rw [e] at this
      exact ⟨_, (hmemB _).2 ⟨_, rfl⟩, this.symm⟩
    · have := (hcm ⟨j.1, by omega⟩).2 (by simp only; omega)
      exact ⟨_, (hmemB _).2 ⟨_, rfl⟩, this⟩
  have hsM : 1 ≤ k → M.Adj (ext stem (2 * k - 1)) (ext stem (2 * k)) := by
    intro hk
    have := (gp.1 (2 * k - 1) (by omega)).2.2 (by omega)
    rwa [show 2 * k - 1 + 1 = 2 * k by omega] at this
  refine ⟨k, ext stem, gp, ?_, ?_, ?_, ?_⟩
  · rw [hs2k]; exact (hmemB _).2 ⟨_, rfl⟩
  · intro i hi
    rw [ext_val _ (by omega)]
    exact hlow ⟨i, hi⟩
  · intro b hb y hy hm
    obtain ⟨j, rfl⟩ := (hmemB b).1 hb
    rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
      rw [hj, ← hs2k] at hm
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exfalso
        subst hk
        exact gp.2.2 y (by simpa using hm)
      · exact ⟨hk, hM _ _ _ hm (hsM hk).symm⟩
    · obtain ⟨z, hz, hmz⟩ := hcm' j hpos
      exact absurd (hM _ _ _ hm hmz ▸ hz) hy
  · intro hk b hb
    obtain ⟨j, rfl⟩ := (hmemB b).1 hb
    rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
      rw [hj, ← hs2k]
      exact ⟨_, (hsM hk).symm⟩
    · obtain ⟨z, _, hmz⟩ := hcm' j hpos
      exact ⟨z, hmz⟩

theorem sol103124 : type_of% @OMA.S_mo_103124.main := by
  intro V _ G M hMM B hB v hv n p hp hpv
  have hM : ∀ u w₁ w₂ : V, M.Adj u w₁ → M.Adj u w₂ → w₁ = w₂ := hMM.1.2
  obtain ⟨k, s, fl⟩ := flower_of_blossom hM hB
  have hP := gp_of_alt hp
  have hpn : ext p n = v := by rw [ext_val p le_rfl]; exact hpv
  have key : ∃ (m : ℕ) (q : ℕ → ContractVert V B),
      GP (contractGraph G B) (contractGraph M B) m q ∧ q m = pr B v ∧ m % 2 = n % 2 := by
    by_cases hs : ∃ a < 2 * k, v = s a
    · obtain ⟨a, ha, hva⟩ := hs
      by_cases hpa : a % 2 = n % 2
      · exact ⟨a, _, sigma_gp hM fl ha.le, by rw [hva], hpa⟩
      · obtain ⟨m, q, h1, h2, h3, -⟩ :=
          wall hM n k s fl _ hP a ha (hpn.trans hva) (Ne.symm hpa)
        exact ⟨m, q, h1, by rw [h2, hva], h3⟩
    · push Not at hs
      have hvB : ext p n ∉ B := by rw [hpn]; exact hv
      have hvs : ∀ a < 2 * k, ext p n ≠ s a := by rw [hpn]; exact hs
      obtain ⟨m, q, h1, h2, h3, -⟩ := liftLast hM (fun t _ => wall hM t) fl hP hvB hvs
      exact ⟨m, q, h1, by rw [h2, hpn], h3⟩
  obtain ⟨m, q, h1, h2, h3⟩ := key
  refine ⟨m, fun i => q i.1, alt_of_gp h1, ?_, h3⟩
  show q m = _
  rw [h2, pr_nmem hv]

end Final

end X154W3

theorem OMA.solution : type_of% @OMA.S_mo_103124.main := X154W3.sol103124

