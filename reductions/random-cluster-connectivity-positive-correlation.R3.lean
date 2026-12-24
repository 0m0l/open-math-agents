import OMAStatements.S_random_cluster_connectivity_positive_correlation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even subdivisions, bounded pinning cost and cubic bipartite graphs

Credit: @SimonkingCat

The first two steps are graph constructions. Only the last asks for
correlation, with a vanishing error along cofinal integer activities.
The original edge weights are physical weights z, so a common reduced
activity t means physical weight q*t on every edge.
-/

namespace OMA.R_random_cluster_connectivity_positive_correlation_R3
open OMA.S_random_cluster_connectivity_positive_correlation
open Finset Filter Topology
open scoped Classical

/-- Split each vertex into a subcubic tree with ports of the same color,
and replace each edge by a fresh even path. S consists of tree edges.
After opening S, π records which paths are complete. The two counts are
the cycle-rank identity and the enumerator of subsets of broken paths.
The bound on the number of pins is independent of the path lengths. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (g : ℕ), ∃ C : ℕ,
    ∀ L : Sym2 (Fin n) → ℕ, (∀ e, Even (L e) ∧ g + 2 ≤ L e) →
    ∃ (m : ℕ) (W : SimpleGraph (Fin m)) (ι : Fin n ↪ Fin m)
      (S : Finset (Sym2 (Fin m))) (π : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin n))),
      (∀ v, Nat.card {u // W.Adj v u} ≤ 3) ∧
      (∃ b : Fin m → Bool, ∀ u v, W.Adj u v → b u ≠ b v) ∧
      (∀ v (p : W.Walk v v), p.IsCycle → g ≤ p.length) ∧
      S ⊆ W.edgeFinset ∧ S.card ≤ C ∧
      (∀ F ⊆ W.edgeFinset, S ⊆ F →
        π F ⊆ G.edgeFinset ∧
        componentCount F + F.card = (m - n) + (componentCount (π F) + (π F).card) ∧
        ∀ u v, connectivityEvent (ι u) (ι v) F ↔ connectivityEvent u v (π F)) ∧
      ∀ (A : Finset (Sym2 (Fin n))), A ⊆ G.edgeFinset → ∀ t : ℝ, 0 < t →
        (∑ F ∈ W.edgeFinset.powerset with S ⊆ F ∧ π F = A, t ^ F.card) =
          t ^ S.card * ∏ e ∈ G.edgeFinset,
            if e ∈ A then t ^ L e else (1 + t) ^ L e - t ^ L e

/-- Approximate the entire old connectivity law at fixed uniform weight.
One possible construction pairs missing degrees with those in a color-reversed
copy using increasingly long strings of cubic two-terminal networks. -/
def H2 : Prop :=
  ∀ (m : ℕ) (W : SimpleGraph (Fin m)) (g : ℕ),
    (∀ v, Nat.card {u // W.Adj v u} ≤ 3) →
    (∃ b : Fin m → Bool, ∀ u v, W.Adj u v → b u ≠ b v) →
    (∀ v (p : W.Walk v v), p.IsCycle → g ≤ p.length) →
    ∀ q w : ℝ, 0 < q → q < 1 → 0 < w →
    ∃ (n : ℕ → ℕ) (J : ∀ i, SimpleGraph (Fin (n i))) (ι : ∀ i, Fin m ↪ Fin (n i))
      (r : ℕ → ℝ),
      (∀ i, 0 < r i) ∧
      (∀ i v, Nat.card {u // (J i).Adj v u} = 3) ∧
      (∀ i, ∃ b : Fin (n i) → Bool, ∀ u v, (J i).Adj u v → b u ≠ b v) ∧
      (∀ i v (p : (J i).Walk v v), p.IsCycle → g ≤ p.length) ∧
      ∀ P : (Fin m → Fin m → Prop) → Prop,
        Tendsto (fun i => r i * partitionSum (J i) q (fun _ => w)
          (fun A => P (fun u v => connectivityEvent (ι i u) (ι i v) A))) atTop
          (𝓝 (partitionSum W q (fun _ => w) (fun A => P (fun u v => connectivityEvent u v A))))

/-- Only a uniform lower bound up to arbitrary additive probability error ε.
The minimum girth may depend on q and ε. The activities need only be cofinal. -/
def H3 : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∀ ε : ℝ, 0 < ε → ∃ g : ℕ, ∀ N : ℕ, ∃ t : ℕ, N < t ∧
    ∀ (m : ℕ) (J : SimpleGraph (Fin m)),
      (∀ v, Nat.card {u // J.Adj v u} = 3) →
      (∃ b : Fin m → Bool, ∀ u v, J.Adj u v → b u ≠ b v) →
      (∀ v (p : J.Walk v v), p.IsCycle → g ≤ p.length) →
      ∀ a b c d : Fin m, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        let M := partitionSum J q (fun _ => q * (t : ℝ))
        M (connectivityEvent a b) * M (connectivityEvent c d) ≤
          M (fun A => connectivityEvent a b A ∧ connectivityEvent c d A) * M (fun _ => True) +
          ε * M (fun _ => True) ^ 2

section Pinning
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {q w : ℝ}

lemma pin_one (hq : 0 < q) (hq' : q ≤ 1) (hw : 0 < w) (e : Sym2 V)
    (he : e ∈ G.edgeFinset) (P : Finset (Sym2 V) → Prop) (hp : Monotone P) :
    partitionSum G q (fun _ => w) P ≤
      (1 + w⁻¹) * partitionSum G q (fun _ => w) (fun A => e ∈ A ∧ P A) := by
  let D := G.edgeFinset.powerset.filter P
  let F := D.filter fun A => e ∉ A
  let J := D.filter fun A => e ∈ A
  let W := weight q (fun _ : Sym2 V => w)
  have hj : partitionSum G q (fun _ => w) (fun A => e ∈ A ∧ P A) = ∑ A ∈ J, W A := by
    unfold partitionSum
    refine sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [J, D, mem_filter, and_assoc, and_left_comm, and_comm]
  have ha : ∀ A ∈ F, insert e A ∈ J := by
    intro A hA
    obtain ⟨h, _⟩ := mem_filter.mp hA
    obtain ⟨hG, hP⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset he (mem_powerset.mp hG)), hp (subset_insert e A) hP⟩, mem_insert_self _ _⟩
  have hi : Set.InjOn (insert e) (F : Set (Finset (Sym2 V))) := by
    intro A hA B hB h
    have h₁ : e ∉ A := (mem_filter.mp hA).2
    have h₂ : e ∉ B := (mem_filter.mp hB).2
    simpa only [erase_insert h₁, erase_insert h₂] using congrArg (fun T => T.erase e) h
  have hb : (∑ A ∈ F, W A) * w ≤ ∑ A ∈ J, W A := by
    rw [sum_mul]
    calc
      _ ≤ ∑ A ∈ F, W (insert e A) := by
        refine sum_le_sum fun A hA => ?_
        have hh : e ∉ A := (mem_filter.mp hA).2
        have hs : spanningGraph A ≤ spanningGraph (insert e A) :=
          SimpleGraph.fromEdgeSet_mono (show (A : Set (Sym2 V)) ⊆ ↑(insert e A) from
            fun _ h => mem_insert_of_mem h)
        have hc : componentCount (insert e A) ≤ componentCount A :=
          Nat.card_le_card_of_surjective _ (SimpleGraph.ConnectedComponent.surjective_map_ofLE hs)
        dsimp [W, weight]
        rw [prod_insert hh, mul_assoc, mul_comm _ w]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq' hc)
          (mul_nonneg hw.le (prod_nonneg fun _ _ => hw.le))
      _ = ∑ A ∈ F.image (insert e), W A := (sum_image hi).symm
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro A hA
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
          exact ha _ hB
        · intro A _ _
          exact mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun _ _ => hw.le)
  rw [hj, add_mul, one_mul]
  change ∑ A ∈ D, W A ≤ _
  rw [← sum_filter_add_sum_filter_not D (fun A => e ∈ A) W]
  apply add_le_add le_rfl
  rw [mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ hw).mpr hb

lemma pin_many (hq : 0 < q) (hq' : q ≤ 1) (hw : 0 < w)
    (S : Finset (Sym2 V)) (hs : S ⊆ G.edgeFinset)
    (P : Finset (Sym2 V) → Prop) (hp : Monotone P) :
    partitionSum G q (fun _ => w) P ≤
      (1 + w⁻¹) ^ S.card * partitionSum G q (fun _ => w) (fun A => S ⊆ A ∧ P A) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    obtain ⟨heG, hSG⟩ := insert_subset_iff.mp hs
    have h := pin_one G hq hq' hw e heG (fun A => S ⊆ A ∧ P A)
      (fun _ _ h hA => ⟨Subset.trans hA.1 h, hp h hA.2⟩)
    rw [card_insert_of_notMem he, pow_succ, mul_assoc]
    simp only [insert_subset_iff, and_assoc]
    exact (ih hSG).trans (mul_le_mul_of_nonneg_left h (by positivity))

end Pinning

section Enumeration

lemma path_factor {q t : ℝ} (ht : 0 < t) {l : ℕ} (hl : 0 < l) :
    q * t ^ l = ((1 + t) ^ l - t ^ l) *
      (q * (t / (1 + t)) ^ l / (1 - (t / (1 + t)) ^ l)) := by
  have hp : 0 < (1 + t) ^ l := by positivity
  have hd : 0 < (1 + t) ^ l - t ^ l :=
    sub_pos.mpr (pow_lt_pow_left₀ (by linarith) ht.le hl.ne')
  rw [div_pow, show 1 - t ^ l / (1 + t) ^ l =
    ((1 + t) ^ l - t ^ l) / (1 + t) ^ l by rw [sub_div, div_self hp.ne']]
  field_simp

lemma factors {α : Type*} [DecidableEq α] {E A : Finset α} (ha : A ⊆ E)
    (q : ℝ) {t : ℝ} (ht : 0 < t) (L : α → ℕ) (hl : ∀ e, 0 < L e) :
    q ^ A.card * (∏ e ∈ E, if e ∈ A then t ^ L e else (1 + t) ^ L e - t ^ L e) =
    (∏ e ∈ E, ((1 + t) ^ L e - t ^ L e)) *
    ∏ e ∈ A, q * (t / (1 + t)) ^ L e / (1 - (t / (1 + t)) ^ L e) := by
  have hi : E ∩ A = A := inter_eq_right.mpr ha
  have aux (f : α → ℝ) : ∏ e ∈ A, f e = ∏ e ∈ E, if e ∈ A then f e else 1 := by
    rw [prod_ite_mem, hi]
  rw [← prod_const, aux (fun _ => q),
    aux (fun e => q * (t / (1 + t)) ^ L e / (1 - (t / (1 + t)) ^ L e)),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases h : e ∈ A
  · simp only [if_pos h]
    exact path_factor ht (hl e)
  · simp only [if_neg h, one_mul, mul_one]

lemma uniform_mass {V : Type*} [Fintype V] (q t : ℝ) (F : Finset (Sym2 V)) :
    weight q (fun _ => q * t) F = q ^ (componentCount F + F.card) * t ^ F.card := by
  rw [weight, prod_const, mul_pow, pow_add, mul_assoc]

end Enumeration

/- Summing all configurations having a prescribed mask of complete paths
produces one positive factor independent of the tested connectivity event. -/
set_option maxHeartbeats 800000 in
lemma weighted_lift (h₁ : H1) (n : ℕ) (G : SimpleGraph (Fin n)) (g : ℕ) :
    ∃ C : ℕ, ∀ (L : Sym2 (Fin n) → ℕ), (∀ e, Even (L e) ∧ g + 2 ≤ L e) →
    ∀ (q t : ℝ), 0 < q → 0 < t →
    ∃ (m : ℕ) (W : SimpleGraph (Fin m)) (ι : Fin n ↪ Fin m)
      (S : Finset (Sym2 (Fin m))) (c : ℝ),
      (∀ v, Nat.card {u // W.Adj v u} ≤ 3) ∧
      (∃ b : Fin m → Bool, ∀ u v, W.Adj u v → b u ≠ b v) ∧
      (∀ v (p : W.Walk v v), p.IsCycle → g ≤ p.length) ∧
      S ⊆ W.edgeFinset ∧ S.card ≤ C ∧ 0 < c ∧
      ∀ P : (Fin n → Fin n → Prop) → Prop,
        partitionSum W q (fun _ => q * t)
          (fun F => S ⊆ F ∧ P (fun u v => connectivityEvent (ι u) (ι v) F)) =
        c * partitionSum G q (fun e => q * (t / (1 + t)) ^ L e / (1 - (t / (1 + t)) ^ L e))
          (fun A => P (fun u v => connectivityEvent u v A)) := by
  obtain ⟨C, hC⟩ := h₁ n G g
  refine ⟨C, ?_⟩
  intro L hL q t hq ht
  obtain ⟨m, W, ι, S, π, hd, hb, hg, hs, hsc, hπ, he⟩ := hC L hL
  let D := ∏ e ∈ G.edgeFinset, ((1 + t) ^ L e - t ^ L e)
  have hl : ∀ e, 0 < L e := fun e => lt_of_lt_of_le (by omega) (hL e).2
  have hdpos : 0 < D := prod_pos fun e _ =>
    sub_pos.mpr (pow_lt_pow_left₀ (by linarith) ht.le (hl e).ne')
  refine ⟨m, W, ι, S, q ^ (m - n) * t ^ S.card * D, hd, hb, hg, hs, hsc, by positivity, ?_⟩
  intro P
  let X := fun F => P (fun u v => connectivityEvent (ι u) (ι v) F)
  let Y := fun A => P (fun u v => connectivityEvent u v A)
  let U := W.edgeFinset.powerset.filter (fun F => S ⊆ F ∧ X F)
  let T := G.edgeFinset.powerset.filter Y
  have hx (F) (hf : F ⊆ W.edgeFinset) (hF : S ⊆ F) : X F = Y (π F) :=
    congrArg P (funext fun u => funext fun v => propext ((hπ F hf hF).2.2 u v))
  have hm : ∀ F ∈ U, π F ∈ T := by
    intro F hF
    obtain ⟨hf, hS, hp⟩ := mem_filter.mp hF
    have hf' := mem_powerset.mp hf
    exact mem_filter.mpr ⟨mem_powerset.mpr (hπ F hf' hS).1, (hx F hf' hS) ▸ hp⟩
  have hU : partitionSum W q (fun _ => q * t) (fun F => S ⊆ F ∧ X F) =
      ∑ F ∈ U, weight q (fun _ => q * t) F := by
    unfold partitionSum
    refine sum_congr ?_ fun _ _ => rfl
    ext F
    simp only [U, mem_filter]
  rw [hU]
  unfold partitionSum
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_congr ?_ ?_
  · ext A
    simp only [T, Y, mem_filter]
  intro A hA
  obtain ⟨ha, hy⟩ := mem_filter.mp hA
  have hA' : A ⊆ G.edgeFinset := mem_powerset.mp ha
  have hfiber : U.filter (fun F => π F = A) =
      W.edgeFinset.powerset.filter (fun F => S ⊆ F ∧ π F = A) := by
    ext F
    simp only [U, mem_filter, mem_powerset]
    constructor
    · exact fun h => ⟨h.1.1, h.1.2.1, h.2⟩
    · rintro ⟨hf, hS, eq⟩
      exact ⟨⟨hf, hS, by rw [hx F hf hS, eq]; exact hy⟩, eq⟩
  rw [hfiber]
  let B := W.edgeFinset.powerset.filter (fun F => S ⊆ F ∧ π F = A)
  have hf : ∑ F ∈ B, weight q (fun _ => q * t) F =
      q ^ ((m - n) + (componentCount A + A.card)) * ∑ F ∈ B, t ^ F.card := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro F hF
    obtain ⟨hf, hS, eq⟩ := mem_filter.mp hF
    rw [uniform_mass, (hπ F (mem_powerset.mp hf) hS).2.1, eq]
  rw [hf]
  unfold B
  rw [he A hA' t ht, pow_add, pow_add]
  have hfactors := factors hA' q ht L hl
  unfold weight D
  rw [show ∀ a b c d e : ℝ, a * (b * c) * (d * e) = a * d * b * (c * e) by
    intros; ring, hfactors]
  ring

/-- Take the first even power below the requested transmission and
add a fixed even length. The loss is at most a factor p^(2*g+4). -/
lemma bracket {p a : ℝ} (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) (ha' : a < 1) (g : ℕ) :
    ∃ l : ℕ, (Even l ∧ g + 2 ≤ l) ∧ a * p ^ (2 * g + 4) ≤ p ^ l ∧ p ^ l ≤ a := by
  have ex := exists_pow_lt_of_lt_one ha (pow_lt_one₀ hp.le hp' (by decide : 2 ≠ 0))
  obtain ⟨k, hk, hprev⟩ : ∃ k : ℕ, (p ^ 2) ^ (k+1) < a ∧ a ≤ (p ^ 2) ^ k := by
    have hf := Nat.find_spec ex
    have hn : Nat.find ex ≠ 0 := by
      intro h
      rw [h, pow_zero] at hf
      exact (not_lt_of_ge ha'.le) hf
    refine ⟨Nat.find ex - 1, ?_, ?_⟩
    · rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    · exact le_of_not_gt (Nat.find_min ex (by omega))
  refine ⟨2*k + (2*g + 4), ⟨⟨k+g+2, by omega⟩, by omega⟩, ?_, ?_⟩
  · rw [pow_add p (2*k), pow_mul p 2 k]
    exact mul_le_mul_of_nonneg_right hprev (by positivity)
  · rw [← pow_mul] at hk
    exact (pow_le_pow_of_le_one hp.le hp'.le (by omega : 2*(k+1) ≤ 2*k+(2*g+4))).trans hk.le

lemma lengths {q z : ℝ} (hq : 0 < q) (hz : 0 < z) (g : ℕ)
    (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hlim : Tendsto t atTop atTop) :
    ∃ L : ℕ → ℕ, (∀ i, Even (L i) ∧ g + 2 ≤ L i) ∧
      Tendsto (fun i => q * (t i / (1 + t i)) ^ L i / (1 - (t i / (1 + t i)) ^ L i))
        atTop (𝓝 z) := by
  let a := z / (q + z)
  let p := fun i => t i / (1 + t i)
  have ha : 0 < a := div_pos hz (by positivity)
  have ha' : a < 1 := (div_lt_one (by positivity : 0 < q + z)).mpr (by linarith)
  have hp (i) : 0 < p i := div_pos (ht i) (by linarith [ht i])
  have hp' (i) : p i < 1 := (div_lt_one (by linarith [ht i] : 0 < 1 + t i)).mpr (by linarith)
  choose L hL hB using fun i => bracket (hp i) (hp' i) ha ha' g
  refine ⟨L, hL, ?_⟩
  have plim : Tendsto p atTop (𝓝 1) := by
    have hh := (tendsto_atTop_add_const_left atTop 1 hlim).inv_tendsto_atTop
    have heq : p = fun i => 1 - (1 + t i)⁻¹ := by
      funext i
      dsimp [p]
      have hu : 0 < 1 + t i := by linarith [ht i]
      field_simp
      ring
    rw [heq]
    simpa only [sub_zero, Pi.inv_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub hh
  have alim : Tendsto (fun i => p i ^ L i) atTop (𝓝 a) := by
    have hlo : Tendsto (fun i => a * p i ^ (2 * g + 4)) atTop (𝓝 a) := by
      simpa only [one_pow, mul_one] using (plim.pow (2 * g + 4)).const_mul a
    exact hlo.squeeze tendsto_const_nhds (fun i => (hB i).1) (fun i => (hB i).2)
  have hh := (alim.const_mul q).div ((tendsto_const_nhds (x := (1 : ℝ))).sub alim)
    (sub_pos.mpr ha').ne'
  have heq : q * a / (1 - a) = z := by
    apply (div_eq_iff (sub_pos.mpr ha').ne').mpr
    dsimp [a]
    field_simp
    ring
  rw [heq] at hh
  exact hh

lemma approximate_edges {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℝ) (z : Sym2 (Fin n) → ℝ)
    (hq : 0 < q) (hz : ∀ e ∈ G.edgeSet, 0 < z e) (g : ℕ)
    (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hlim : Tendsto t atTop atTop) :
    ∃ L : ℕ → Sym2 (Fin n) → ℕ, (∀ i e, Even (L i e) ∧ g + 2 ≤ L i e) ∧
      ∀ P : Finset (Sym2 (Fin n)) → Prop,
      Tendsto (fun i => partitionSum G q
        (fun e => q * (t i / (1 + t i)) ^ L i e / (1 - (t i / (1 + t i)) ^ L i e)) P)
        atTop (𝓝 (partitionSum G q z P)) := by
  let y := fun e => if e ∈ G.edgeSet then z e else 1
  have hy (e) : 0 < y e := by
    dsimp [y]
    split
    · exact hz _ ‹_›
    · exact zero_lt_one
  choose K hK hk using fun e => lengths hq (hy e) g t ht hlim
  refine ⟨fun i e => K e i, fun i e => hK e i, ?_⟩
  intro P
  unfold partitionSum weight
  refine tendsto_finsetSum _ fun A hA => Tendsto.const_mul _ (tendsto_finsetProd _ ?_)
  intro e he
  have hG := SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp (mem_filter.mp hA).1 he)
  simpa only [y, if_pos hG] using hk e

lemma pin_bounds {m : ℕ} (W : SimpleGraph (Fin m)) {q t c : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (ht : 0 < t) (hc : 0 < c)
    (S : Finset (Sym2 (Fin m))) (hs : S ⊆ W.edgeFinset) {C : ℕ} (hsc : S.card ≤ C)
    (P : Finset (Sym2 (Fin m)) → Prop) (hp : Monotone P) {x : ℝ}
    (hx : partitionSum W q (fun _ => q*t) (fun F => S ⊆ F ∧ P F) = c * x) :
    x ≤ c⁻¹ * partitionSum W q (fun _ => q*t) P ∧
    c⁻¹ * partitionSum W q (fun _ => q*t) P ≤ (1 + (q*t)⁻¹)^C * x := by
  have hnonneg (F : Finset (Sym2 (Fin m))) : 0 ≤ weight q (fun _ => q*t) F :=
    mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun _ _ => (mul_pos hq ht).le)
  have hpos : 0 ≤ partitionSum W q (fun _ => q*t) (fun F => S ⊆ F ∧ P F) :=
    sum_nonneg fun F _ => hnonneg F
  constructor
  · rw [le_inv_mul_iff₀ hc, ← hx]
    unfold partitionSum
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun F _ _ => hnonneg F)
    intro F h
    simp only [mem_filter] at h ⊢
    exact ⟨h.1, h.2.2⟩
  · rw [inv_mul_le_iff₀ hc]
    have hu := pin_many W hq hq' (mul_pos hq ht) S hs P hp
    refine hu.trans ?_
    have hr : 1 ≤ 1 + (q*t)⁻¹ := le_add_of_nonneg_right (by positivity)
    rw [mul_left_comm c, ← hx]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hsc) hpos

/- The sequence is common to all increasing tests of the connectivity relation. -/
set_option maxHeartbeats 900000 in
lemma realize (h₁ : H1) {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℝ)
    (z : Sym2 (Fin n) → ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (g : ℕ) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hlim : Tendsto t atTop atTop) :
    ∃ (m : ℕ → ℕ) (W : ∀ i, SimpleGraph (Fin (m i))) (ι : ∀ i, Fin n ↪ Fin (m i))
      (r : ℕ → ℝ),
      (∀ i v, Nat.card {u // (W i).Adj v u} ≤ 3) ∧
      (∀ i, ∃ b : Fin (m i) → Bool, ∀ u v, (W i).Adj u v → b u ≠ b v) ∧
      (∀ i v (p : (W i).Walk v v), p.IsCycle → g ≤ p.length) ∧
      ∀ P : (Fin n → Fin n → Prop) → Prop, Monotone P →
        Tendsto (fun i => r i * partitionSum (W i) q (fun _ => q * t i)
          (fun A => P (fun u v => connectivityEvent (ι i u) (ι i v) A))) atTop
          (𝓝 (partitionSum G q z (fun A => P (fun u v => connectivityEvent u v A)))) := by
  obtain ⟨L, hL, hP⟩ := approximate_edges G q z hq hz g t ht hlim
  obtain ⟨C, hC⟩ := weighted_lift h₁ n G g
  choose m W ι S c h using fun i => hC (L i) (hL i) q (t i) hq (ht i)
  refine ⟨m, W, ι, fun i => (c i)⁻¹, fun i => (h i).1, fun i => (h i).2.1,
    fun i => (h i).2.2.1, ?_⟩
  intro P hp
  let X := fun i F => P (fun u v => connectivityEvent (ι i u) (ι i v) F)
  have mono (i) : Monotone (X i) := by
    intro A B hab
    apply hp
    intro u v
    exact fun hh => SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono
      (show (A : Set (Sym2 (Fin (m i)))) ⊆ ↑B from fun _ he => hab he)) hh
  have bound (i) := pin_bounds (W i) hq hq'.le (ht i) (h i).2.2.2.2.2.1
    (S i) (h i).2.2.2.1 (h i).2.2.2.2.1 (X i) (mono i) ((h i).2.2.2.2.2.2 P)
  have herr : Tendsto (fun i => (1 + (q * t i)⁻¹)^C) atTop (𝓝 1) := by
    have hz' := (hlim.const_mul_atTop hq).inv_tendsto_atTop
    simpa only [Pi.inv_apply, add_zero, one_pow] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hz').pow C
  have hlo := hP (fun A => P (fun u v => connectivityEvent u v A))
  have hhi := herr.mul hlo
  rw [one_mul] at hhi
  exact hlo.squeeze hhi (fun i => (bound i).1) (fun i => (bound i).2)

/-- Homogeneity permits a different common normalization on every graph. -/
lemma pass_limit {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℝ) (z : Sym2 (Fin n) → ℝ)
    (ε : ℝ) (a b c d : Fin n) (m : ℕ → ℕ) (J : ∀ i, SimpleGraph (Fin (m i)))
    (ι : ∀ i, Fin n ↪ Fin (m i)) (w r : ℕ → ℝ)
    (hc : ∀ P : (Fin n → Fin n → Prop) → Prop, Monotone P →
      Tendsto (fun i => r i * partitionSum (J i) q (fun _ => w i)
        (fun A => P (fun u v => connectivityEvent (ι i u) (ι i v) A))) atTop
        (𝓝 (partitionSum G q z (fun A => P (fun u v => connectivityEvent u v A)))))
    (hs : ∀ i, let M := partitionSum (J i) q (fun _ => w i)
               let X := connectivityEvent (ι i a) (ι i b)
               let Y := connectivityEvent (ι i c) (ι i d)
               M X * M Y ≤ M (fun A => X A ∧ Y A) * M (fun _ => True) +
                 ε * M (fun _ => True) ^ 2) :
    let M := partitionSum G q z
    M (connectivityEvent a b) * M (connectivityEvent c d) ≤
      M (fun A => connectivityEvent a b A ∧ connectivityEvent c d A) * M (fun _ => True) +
      ε * M (fun _ => True) ^ 2 := by
  have hx := hc (fun R => R a b) (fun _ _ h => h a b)
  have hy := hc (fun R => R c d) (fun _ _ h => h c d)
  have ha := hc (fun R => R a b ∧ R c d)
    (fun _ _ h hR => ⟨h a b hR.1, h c d hR.2⟩)
  have ht := hc (fun _ => True) (fun _ _ _ h => h)
  refine le_of_tendsto_of_tendsto (hx.mul hy)
    ((ha.mul ht).add ((ht.pow 2).const_mul ε)) (Eventually.of_forall ?_)
  intro i
  have scaled := mul_le_mul_of_nonneg_left (hs i) (sq_nonneg (r i))
  dsimp only at scaled ⊢
  convert scaled using 1 <;> ring

lemma subcubic (h₂ : H2) {q ε : ℝ} (hq : 0 < q) (hq' : q < 1)
    {g : ℕ} {w : ℝ} (hw : 0 < w)
    (hs : ∀ (m : ℕ) (J : SimpleGraph (Fin m)),
      (∀ v, Nat.card {u // J.Adj v u} = 3) →
      (∃ b : Fin m → Bool, ∀ u v, J.Adj u v → b u ≠ b v) →
      (∀ v (p : J.Walk v v), p.IsCycle → g ≤ p.length) →
      ∀ a b c d : Fin m, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        let M := partitionSum J q (fun _ => w)
        M (connectivityEvent a b) * M (connectivityEvent c d) ≤
          M (fun A => connectivityEvent a b A ∧ connectivityEvent c d A) * M (fun _ => True) +
          ε * M (fun _ => True) ^ 2)
    (m : ℕ) (W : SimpleGraph (Fin m)) (hd : ∀ v, Nat.card {u // W.Adj v u} ≤ 3)
    (hb : ∃ b : Fin m → Bool, ∀ u v, W.Adj u v → b u ≠ b v)
    (hg : ∀ v (p : W.Walk v v), p.IsCycle → g ≤ p.length)
    (a b c d : Fin m) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let M := partitionSum W q (fun _ => w)
    M (connectivityEvent a b) * M (connectivityEvent c d) ≤
      M (fun A => connectivityEvent a b A ∧ connectivityEvent c d A) * M (fun _ => True) +
      ε * M (fun _ => True) ^ 2 := by
  obtain ⟨n, J, ι, r, _, hj, ht, hp, hc⟩ := h₂ m W g hd hb hg q w hq hq' hw
  refine pass_limit W q (fun _ => w) ε a b c d n J ι (fun _ => w) r (fun P _ => hc P) ?_
  intro i
  have hi := (ι i).injective
  exact hs _ _ (hj i) (ht i) (hp i) _ _ _ _ (hi.ne hab) (hi.ne hac) (hi.ne had)
    (hi.ne hbc) (hi.ne hbd) (hi.ne hcd)

lemma finite_labels (h₁ : H1) (h₂ : H2) (h₃ : H3) {n : ℕ} (G : SimpleGraph (Fin n))
    (q : ℝ) (z : Sym2 (Fin n) → ℝ) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    CorrelationInequality G q z a b c d := by
  let M := partitionSum G q z
  let X := connectivityEvent a b
  let Y := connectivityEvent c d
  let J := M (fun A => X A ∧ Y A)
  let Z := M (fun _ => True)
  have approx (ε : ℝ) (he : 0 < ε) : M X * M Y ≤ J * Z + ε * Z ^ 2 := by
    obtain ⟨g, hg⟩ := h₃ q hq hq' ε he
    choose T hT hs using hg
    let t : ℕ → ℝ := fun i => (T i : ℝ)
    have ht (i) : 0 < t i := Nat.cast_pos.mpr (Nat.zero_le i |>.trans_lt (hT i))
    have hlim : Tendsto t atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun i => (hT i).le) tendsto_id)
    obtain ⟨m, W, ι, r, hd, hb, hp, hc⟩ := realize h₁ G q z hq hq' hz g t ht hlim
    refine pass_limit G q z ε a b c d m W ι (fun i => q * t i) r hc ?_
    intro i
    have hi := (ι i).injective
    exact subcubic h₂ hq hq' (mul_pos hq (ht i)) (hs i) _ _ (hd i) (hb i) (hp i)
      _ _ _ _ (hi.ne hab) (hi.ne hac) (hi.ne had) (hi.ne hbc) (hi.ne hbd) (hi.ne hcd)
  have h : Tendsto (fun ε : ℝ => J * Z + ε * Z ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (J * Z)) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := J * Z)).add
        ((show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (Z ^ 2))
  exact ge_of_tendsto h (eventually_mem_nhdsWithin.mono fun ε he => approx ε he)

/- Relabel by a finite ordinal without changing any configuration weight. -/
set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_random_cluster_connectivity_positive_correlation.main := by
  intro h₁ h₂ h₃ V _ G q z hq hq' hz a b c d hab hac had hbc hbd hcd
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let f := e.toEmbedding.sym2Map
  let J := G.map e.toEmbedding
  let y := fun i : Sym2 (Fin n) => z (i.map e.symm)
  have edges : J.edgeFinset = G.edgeFinset.map f := by
    exact SimpleGraph.edgeFinset_map e.toEmbedding G
  have yz (i : Sym2 V) : y (f i) = z i := by
    change z ((i.map e).map e.symm) = z i
    simp [Sym2.map_map]
  have hy (i) (hi : i ∈ J.edgeSet) : 0 < y i := by
    have hi' := SimpleGraph.mem_edgeFinset.mpr hi
    rw [edges] at hi'
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi'
    rw [yz]
    exact hz j (SimpleGraph.mem_edgeFinset.mp hj)
  let φ (A : Finset (Sym2 V)) : spanningGraph A ≃g spanningGraph (A.map f) :=
    ⟨e, by
      intro u v
      simp only [spanningGraph, SimpleGraph.fromEdgeSet_adj, mem_coe]
      change f s(u,v) ∈ A.map f ∧ e u ≠ e v ↔ s(u,v) ∈ A ∧ u ≠ v
      rw [Finset.mem_map', e.injective.ne_iff]⟩
  have reach (u v : V) (A : Finset (Sym2 V)) :
      connectivityEvent (e u) (e v) (A.map f) ↔ connectivityEvent u v A :=
    SimpleGraph.Iso.reachable_iff (φ := φ A)
  have sums (P : Finset (Sym2 V) → Prop) (Q : Finset (Sym2 (Fin n)) → Prop)
      (h : ∀ A, Q (A.map f) ↔ P A) :
      partitionSum G q z P = partitionSum J q y Q := by
    unfold partitionSum
    have he : ∀ {i : Fintype J.edgeSet} {j : Fintype G.edgeSet},
        @SimpleGraph.edgeFinset _ J i = (@SimpleGraph.edgeFinset _ G j).map f := by
      intro i j
      ext x
      have hm := congrArg (fun T => x ∈ T) edges
      simp only [Finset.mem_map, SimpleGraph.mem_edgeFinset, eq_iff_iff] at hm ⊢
      exact hm
    rw [he (j := inferInstance)]
    refine sum_bij (fun A _ => A.map f) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [mem_filter, mem_powerset, map_subset_map, h] at hA ⊢
      exact hA
    · exact fun _ _ _ _ he => map_inj.mp he
    · intro B hB
      obtain ⟨hs, hb⟩ := mem_filter.mp hB
      obtain ⟨A, ha, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hs)
      exact ⟨A, mem_filter.mpr ⟨mem_powerset.mpr ha, (h A).mp hb⟩, rfl⟩
    · intro A _
      have hc : componentCount A = componentCount (A.map f) :=
        Nat.card_congr (φ A).connectedComponentEquiv
      simp only [weight, hc, prod_map, yz]
  have hj := finite_labels h₁ h₂ h₃ J q y hq hq' hy (e a) (e b) (e c) (e d)
    (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne had)
    (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hcd)
  unfold CorrelationInequality
  rw [sums _ _ (reach a b), sums _ _ (reach c d),
    sums _ (fun A => connectivityEvent (e a) (e b) A ∧ connectivityEvent (e c) (e d) A)
      (fun A => and_congr (reach a b A) (reach c d A)),
    sums (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)]
  exact hj

end OMA.R_random_cluster_connectivity_positive_correlation_R3
