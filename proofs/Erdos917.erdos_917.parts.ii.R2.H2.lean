import OMAReductions.R_Erdos917_erdos_917_parts_ii_R2
import Mathlib

-- Step Erdos917.erdos_917.parts.ii.R2.H2: hypothesis H2 of reduction Erdos917.erdos_917.parts.ii.R2
-- Credit: @MBimrose
/-!
# The lower half of Erdős Problem 917(ii)

`H2` of reduction `Erdos917.erdos_917.parts.ii.R2` is the one-sided statement

  `∀ ε > 0, ∀ᶠ n, (1/4 - ε) * n^2 ≤ f_6(n)`,

i.e. that 6-critical graphs on `n` vertices can have `(1/4 - o(1)) n^2` edges. This is the
provable half of the asymptotic `f_6(n) ~ n^2/4`; the matching upper half (that every 6-critical
graph has at most `(1/4 + o(1)) n^2` edges) is the open core and is `H1` of the same reduction.

## Proof

Everything reduces to the merged reduction `Erdos917.erdos_917.variants.three_dvd.R1`
(its hypotheses `H1`–`H3` and its lemma `lower` are reproduced verbatim below, since the lint
for a step file allows only the target module and Mathlib as imports), instantiated at `t = 2`,
i.e. `k = 3 t = 6`:

* `hH1`: an odd cycle is `3`-critical;
* `hH2`: Dirac's join: the join of a `k₁`-critical and a `k₂`-critical graph is `(k₁+k₂)`-critical;
* `hH3`: the Hajós sum of a `6`-critical graph with `K_6` is `6`-critical and adds `5` vertices
  and `14` edges — this is what flips the parity of the order, and hence what makes the bound
  hold for odd `n` as well (the join alone gives only even orders `p + q`, `p, q` odd);
* `lower` at `t = 2` and `n ≥ 40` then gives `n^2 - 10 n - 72 ≤ 4 * f_6(n)`, i.e.
  `f_6(n) ≥ n^2/4 - (5/2) n - 18`, and the linear error is absorbed by `ε n^2` once `n > 44/ε`.
-/

namespace OMA.R_Erdos917_erdos_917_variants_three_dvd_R1

open Filter Asymptotics

/-- Odd cycles are `3`-critical: `C_b` has `b` vertices and `b` edges. -/
def H1 : Prop := ∀ b : ℕ, Odd b → 3 ≤ b → (∃ G : SimpleGraph (Fin (b)), Erdos917.IsKCritical G (3) ∧ G.edgeSet.ncard = (b))

/-- Dirac's join: the join of a `k₁`-critical and a `k₂`-critical graph is `(k₁ + k₂)`-critical. -/
def H2 : Prop := ∀ k₁ k₂ n₁ n₂ e₁ e₂ : ℕ, 3 ≤ k₁ → 3 ≤ k₂ → (∃ G : SimpleGraph (Fin (n₁)), Erdos917.IsKCritical G (k₁) ∧ G.edgeSet.ncard = (e₁)) → (∃ G : SimpleGraph (Fin (n₂)), Erdos917.IsKCritical G (k₂) ∧ G.edgeSet.ncard = (e₂)) →
  (∃ G : SimpleGraph (Fin (n₁ + n₂)), Erdos917.IsKCritical G (k₁ + k₂) ∧ G.edgeSet.ncard = (e₁ + e₂ + n₁ * n₂))

/-- Hajós sum with `K_6`: delete an edge `xy` of a `6`-critical graph `G` and an edge `uv` of `K_6`,
identify `x` with `u` and add the edge `yv`. The result is `6`-critical, with `5` more vertices and
`14` more edges. -/
def H3 : Prop := ∀ n e : ℕ, (∃ G : SimpleGraph (Fin n), Erdos917.IsKCritical G 6 ∧ G.edgeSet.ncard = e) →
  (∃ G : SimpleGraph (Fin (n + 5)), Erdos917.IsKCritical G 6 ∧ G.edgeSet.ncard = e + 14)

/-- The open part: the conjectured value is asymptotically an upper bound when `3 ∣ k`. -/
def H4 : Prop := ∀ k : ℕ, 6 ≤ k → 3 ∣ k → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n : ℕ in atTop, (Erdos917.f k n : ℝ) ≤ (1 + ε) * Erdos917.conjecturedValue k n

/-- Joining `r` further odd cycles `C_b` to a `k₀`-critical graph. -/
lemma iter (h1 : H1) (h2 : H2) {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {k₀ a e : ℕ} (hk₀ : 3 ≤ k₀)
    (h : (∃ G : SimpleGraph (Fin (a)), Erdos917.IsKCritical G (k₀) ∧ G.edgeSet.ncard = (e))) :
    ∀ r : ℕ, ∃ E : ℕ,
      (∃ G : SimpleGraph (Fin (a + r * b)), Erdos917.IsKCritical G (k₀ + 3 * r) ∧
        G.edgeSet.ncard = (E)) ∧
      2 * E + r * b ^ 2 = 2 * e + 2 * r * b + 2 * a * r * b + r ^ 2 * b ^ 2 := by
  intro r
  induction r with
  | zero =>
    refine ⟨e, ?_, by ring⟩
    have h' : a + 0 * b = a := by simp
    have h2 : k₀ + 3 * 0 = k₀ := by simp
    rw [h', h2]
    exact h
  | succ r ih =>
    obtain ⟨E, hE, hE2⟩ := ih
    have hj := h2 (k₀ + 3 * r) 3 (a + r * b) b E b (by omega) le_rfl hE (h1 b hb hb3)
    refine ⟨E + b + (a + r * b) * b, ?_, ?_⟩
    · have e1 : k₀ + 3 * (r + 1) = k₀ + 3 * r + 3 := by ring
      have e2 : a + (r + 1) * b = a + r * b + b := by ring
      rw [e1, e2]
      exact hj
    · nlinarith [hE2]

/-- The `6`-critical core on `2x + d` vertices with at least `x (x + d - 5)` edges. -/
lemma core (h1 : H1) (h2 : H2) (h3 : H3) {x d : ℕ} (hx : Odd x) (hx8 : 8 ≤ x) :
    ∃ e : ℕ, (∃ G : SimpleGraph (Fin (2 * x + d)), Erdos917.IsKCritical G 6 ∧
      G.edgeSet.ncard = e) ∧ x * (x + d) ≤ e + 5 * x := by
  have hx3 : 3 ≤ x := by omega
  rcases Nat.even_or_odd d with hd | hd
  · have hc : Odd (x + d) := hx.add_even hd
    have hj := h2 3 3 x (x + d) x (x + d) le_rfl le_rfl (h1 x hx hx3) (h1 (x + d) hc (by omega))
    refine ⟨x + (x + d) + x * (x + d), ?_, by nlinarith⟩
    have e1 : 2 * x + d = x + (x + d) := by ring
    rw [e1]
    exact hj
  · obtain ⟨m, hm⟩ := hd
    -- `c = x + d - 5` is odd
    have hc : Odd (x + 2 * m + 1 - 5) := by
      obtain ⟨y, hy⟩ := hx
      exact ⟨y + m - 2, by omega⟩
    have hj := h2 3 3 x (x + 2 * m + 1 - 5) x (x + 2 * m + 1 - 5) le_rfl le_rfl (h1 x hx hx3)
      (h1 _ hc (by omega))
    have hh := h3 _ _ hj
    refine ⟨x + (x + 2 * m + 1 - 5) + x * (x + 2 * m + 1 - 5) + 14, ?_, ?_⟩
    · have e1 : 2 * x + d = x + (x + 2 * m + 1 - 5) + 5 := by omega
      rw [e1]
      exact hh
    · have e2 : x + 2 * m + 1 - 5 + 5 = x + d := by omega
      have e3 : x * (x + d) = x * (x + 2 * m + 1 - 5) + 5 * x := by
        rw [← e2]; ring
      rw [e3]
      omega

/-- The lower bound `2 t f_k(n) ≥ (t - 1) n^2 - 10 n - 9 t^3` for every large `n`. -/
lemma lower (h1 : H1) (h2 : H2) (h3 : H3) (t : ℕ) (ht : 2 ≤ t) (n : ℕ) (hn : 20 * t ≤ n) :
    ((t : ℝ) - 1) * (n : ℝ) ^ 2 - 10 * n - 9 * (t : ℝ) ^ 3 ≤
      2 * t * (Erdos917.f (3 * t) n : ℝ) := by
  -- `n = 2 t q + s` with `s < 2 t`; take `x = 2 q - 1` and `d = n - t x = s + t`
  set q := n / (2 * t) with hq
  set s := n % (2 * t) with hs
  have hdiv : 2 * t * q + s = n := Nat.div_add_mod n (2 * t)
  have hs2 : s < 2 * t := Nat.mod_lt _ (by omega)
  have hq5 : 5 ≤ q := by
    by_contra hcon
    push Not at hcon
    have : 2 * t * q ≤ 2 * t * 4 := Nat.mul_le_mul_left _ (by omega)
    omega
  set x := 2 * q - 1 with hxdef
  set d := s + t with hddef
  have hx : Odd x := ⟨q - 1, by omega⟩
  have hx8 : 8 ≤ x := by omega
  have hntx : t * x + d = n := by
    have : t * x = 2 * t * q - t := by
      rw [hxdef, Nat.mul_sub, mul_one]; ring_nf
    have h2tq : t ≤ 2 * t * q := by nlinarith
    omega
  obtain ⟨e, hP, he⟩ := core h1 h2 h3 hx hx8 (d := d)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, t = r + 2 := ⟨t - 2, by omega⟩
  obtain ⟨E, hE, hE2⟩ := iter h1 h2 hx (by omega) (by norm_num : 3 ≤ 6) hP r
  have hsize : 2 * x + d + r * x = n := by rw [← hntx, hr]; ring
  have hk : 6 + 3 * r = 3 * t := by omega
  rw [hsize, hk] at hE
  obtain ⟨G, hG, hGE⟩ := hE
  have hfE : (E : ℝ) ≤ (Erdos917.f (3 * t) n : ℝ) := by
    have := Erdos917.edgeSet_ncard_le_f hG
    rw [hGE] at this
    exact_mod_cast this
  -- real arithmetic
  have hE2R : (2 : ℝ) * E + r * x ^ 2 =
      2 * e + 2 * r * x + 2 * (2 * x + d) * r * x + r ^ 2 * x ^ 2 := by exact_mod_cast hE2
  have heR : (x : ℝ) * (x + d) ≤ e + 5 * x := by exact_mod_cast he
  have hnR : (n : ℝ) = t * x + d := by exact_mod_cast hntx.symm
  have htR : (t : ℝ) = r + 2 := by exact_mod_cast hr
  have hdR : (d : ℝ) ≤ 3 * t := by
    have : d ≤ 3 * t := by omega
    exact_mod_cast this
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  -- `t * 2E - (t - 1) n^2 ≥ -10 t x - (t - 1) d^2`
  have key : ((t : ℝ) - 1) * (n : ℝ) ^ 2 - 10 * t * x - ((t : ℝ) - 1) * d ^ 2 ≤ t * (2 * E) := by
    have h2E : (2 : ℝ) * E ≥ 2 * (x * (x + d) - 5 * x) + 2 * (2 * x + d) * r * x +
        r * (r - 1) * x ^ 2 := by nlinarith [hE2R, heR]
    rw [hnR, htR]
    rw [htR] at ht0
    have hmul := mul_le_mul_of_nonneg_left h2E ht0
    nlinarith [hmul]
  have htx : (t : ℝ) * x ≤ n := by rw [hnR]; linarith
  have hd2 : ((t : ℝ) - 1) * d ^ 2 ≤ 9 * (t : ℝ) ^ 3 := by
    have h1t : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have hdd : (d : ℝ) ^ 2 ≤ 9 * (t : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h10 : 10 * (t : ℝ) * x ≤ 10 * n := by nlinarith
  nlinarith [hfE]

end OMA.R_Erdos917_erdos_917_variants_three_dvd_R1

open SimpleGraph Finset
namespace OMA.OddCycle

def diracParity {k : ℕ} (r u : Fin (k + 3)) : Fin 2 :=
  ⟨(u - r).val % 2, Nat.mod_lt _ (by decide)⟩

lemma diracCycle_step {k : ℕ} {u v : Fin (k + 3)}
    (hadj : (cycleGraph (k + 3)).Adj u v) : u + 1 = v ∨ v + 1 = u := by
  rcases (cycleGraph_adj (n := k + 1)).mp hadj with h | h
  · right
    calc
      v + 1 = (u - v) + v := by rw [h]; exact add_comm _ _
      _ = u := sub_add_cancel _ _
  · left
    calc
      u + 1 = (v - u) + u := by rw [h]; exact add_comm _ _
      _ = v := sub_add_cancel _ _

lemma diracParity_eq_of_step {k : ℕ} {r u v : Fin (k + 3)}
    (hstep : u + 1 = v) (heq : diracParity r u = diracParity r v) : v = r := by
  let w := u - r
  have hshift : v - r = w + 1 := by
    rw [← hstep]
    dsimp only [w]
    abel
  have hpar : w.val % 2 = (v - r).val % 2 := congrArg Fin.val heq
  have hval : (v - r).val = (w.val + 1) % (k + 3) := by
    rw [hshift, Fin.val_add, Fin.val_one]
  have hwrap : w.val + 1 = k + 3 := by
    by_contra h
    have hlt : w.val + 1 < k + 3 := by have := w.isLt; omega
    rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  have hz : v - r = 0 := by
    apply Fin.ext
    rw [hval, hwrap, Nat.mod_self]
    rfl
  exact sub_eq_zero.mp hz

lemma diracParity_collision {k : ℕ} {r u v : Fin (k + 3)}
    (hadj : (cycleGraph (k + 3)).Adj u v) (h : diracParity r u = diracParity r v) :
    (u + 1 = v ∧ v = r) ∨ (v + 1 = u ∧ u = r) :=
  (diracCycle_step hadj).imp (fun hs => ⟨hs, diracParity_eq_of_step hs h⟩)
    (fun hs => ⟨hs, diracParity_eq_of_step hs h.symm⟩)

lemma diracParity_valid_away {k : ℕ} {r u v : Fin (k + 3)} (hu : u ≠ r) (hv : v ≠ r)
    (hadj : (cycleGraph (k + 3)).Adj u v) : diracParity r u ≠ diracParity r v := by
  intro h
  exact (diracParity_collision hadj h).elim (fun hc => hv hc.2) (fun hc => hu hc.2)

lemma diracParity_valid_without_edge {k : ℕ} {a b u v : Fin (k + 3)} (hab : a + 1 = b)
    (hpair : s(u, v) ≠ s(a, b)) (hadj : (cycleGraph (k + 3)).Adj u v) :
    diracParity b u ≠ diracParity b v := by
  intro h
  rcases diracParity_collision hadj h with ⟨hstep, hv⟩ | ⟨hstep, hu⟩
  · have hu : u = a := add_right_cancel (hstep.trans (hv.trans hab.symm))
    exact hpair (Sym2.eq_iff.mpr (Or.inl ⟨hu, hv⟩))
  · have hv : v = a := add_right_cancel (hstep.trans (hu.trans hab.symm))
    exact hpair (Sym2.eq_iff.mpr (Or.inr ⟨hu, hv⟩))

end OMA.OddCycle

open OMA.OddCycle

theorem hH1 : OMA.R_Erdos917_erdos_917_variants_three_dvd_R1.H1 := by
  intro b hodd hb
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b-3, by omega⟩
  let G := cycleGraph (k+3)
  have hχ : G.chromaticNumber = 3 := chromaticNumber_cycleGraph_of_odd _ (by omega) hodd
  refine ⟨G, ⟨⟨hχ, ?_⟩, ?_⟩, ?_⟩
  · intro r
    let S := (⊤ : G.Subgraph).deleteVerts ({r} : Set _)
    change S.coe.chromaticNumber < (⊤ : G.Subgraph).coe.chromaticNumber
    rw [chromaticNumber_congr (Subgraph.topIso (G := G)), hχ]
    have hcol : S.coe.Colorable 2 := by
      refine ⟨Coloring.mk (fun x => diracParity r x.val) ?_⟩
      intro x y h
      exact diracParity_valid_away x.property.2 y.property.2 (S.coe_adj_sub _ _ h)
    exact hcol.chromaticNumber_le.trans_lt (by decide)
  · refine Sym2.ind fun a b (hab : G.Adj a b) => ?_
    change (G.deleteEdges {s(a,b)}).chromaticNumber < G.chromaticNumber
    rw [hχ]
    have del (c e : Fin (k+3)) (hce : c+1 = e) : (G.deleteEdges {s(c,e)}).Colorable 2 := by
      refine ⟨Coloring.mk (diracParity e) ?_⟩
      intro x y h
      obtain ⟨hxy, hne⟩ := deleteEdges_adj.mp h
      exact diracParity_valid_without_edge hce hne hxy
    rcases diracCycle_step hab with h | h
    · exact (del a b h).chromaticNumber_le.trans_lt (by decide)
    · rw [Sym2.eq_swap]
      exact (del b a h).chromaticNumber_le.trans_lt (by decide)
  · rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have h := sum_degrees_eq_twice_card_edges G
    simp only [G, cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    change (cycleGraph (k+3)).edgeFinset.card = _
    omega



namespace OMA.DiracJoin
open Finset SimpleGraph

lemma colorable_of {V : Type*} (H : SimpleGraph V) (K : ℕ) (col : V → ℕ)
    (hb : ∀ x, col x < K) (hp : ∀ x y, H.Adj x y → col x ≠ col y) : H.Colorable K :=
  ⟨Coloring.mk (fun x => ⟨col x, hb x⟩) (fun {x y} h heq => hp x y h (congrArg Fin.val heq))⟩

lemma isKCritical_of_edge_critical {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (hcol : G.Colorable k) (hnot : ¬ G.Colorable (k - 1))
    (hdeg : ∀ v : V, ∃ w : V, G.Adj v w)
    (hedge : ∀ u w : V, G.Adj u w → (G.deleteEdges {s(u, w)}).Colorable (k - 1)) :
    Erdos917.IsKCritical G k := by
  have hle_chi : (k : ℕ∞) ≤ G.chromaticNumber := by
    rw [le_chromaticNumber_iff_not_colorable (by omega)]
    exact hnot
  have hchi : G.chromaticNumber = (k : ℕ∞) :=
    le_antisymm hcol.chromaticNumber_le hle_chi
  refine ⟨⟨hchi, ?_⟩, ?_⟩
  · intro v
    unfold Subgraph.IsCriticalVertex Subgraph.IsCriticalVerts
    obtain ⟨w, hvw⟩ := hdeg v
    obtain ⟨C⟩ := hedge v w hvw
    have hdel : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable (k - 1) := by
      refine ⟨Coloring.mk (fun a => C a.val) ?_⟩
      intro a b hab
      rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj] at hab
      obtain ⟨_, ha, _, hb, hab⟩ := hab
      rw [Subgraph.top_adj] at hab
      apply C.valid
      rw [deleteEdges_adj]
      refine ⟨hab, ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact ha (Set.mem_singleton_iff.mpr h1)
      · exact hb (Set.mem_singleton_iff.mpr h2)
    have htop_le : (k : ℕ∞) ≤ (⊤ : G.Subgraph).coe.chromaticNumber := by
      rw [le_chromaticNumber_iff_not_colorable (by omega)]
      rintro ⟨C'⟩
      exact hnot ⟨Coloring.mk (fun x => C' ⟨x, trivial⟩) (fun h => C'.valid (by simpa using h))⟩
    exact lt_of_le_of_lt hdel.chromaticNumber_le
      (lt_of_lt_of_le (by exact_mod_cast (by omega : k - 1 < k)) htop_le)
  · intro e he
    unfold IsCriticalEdge IsCriticalEdges
    revert he
    refine Sym2.ind (fun u w huw => ?_) e
    rw [mem_edgeSet] at huw
    exact lt_of_le_of_lt (hedge u w huw).chromaticNumber_le
      (lt_of_lt_of_le (by exact_mod_cast (by omega : k - 1 < k)) hle_chi)

lemma isKCritical_transport {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) {k : ℕ} (hk : 1 ≤ k)
    (hcol : G.Colorable k) (hnot : ¬ G.Colorable (k - 1))
    (hdeg : ∀ v : V, ∃ w : V, G.Adj v w)
    (hedge : ∀ u w : V, G.Adj u w → (G.deleteEdges {s(u, w)}).Colorable (k - 1)) :
    Erdos917.IsKCritical (G.map e.toEmbedding) k := by
  refine isKCritical_of_edge_critical _ hk ?_ ?_ ?_ ?_
  · obtain ⟨C⟩ := hcol
    refine ⟨Coloring.mk (fun w => C (e.symm w)) ?_⟩
    intro x y hxy
    rw [map_adj] at hxy
    obtain ⟨u, v, huv, rfl, rfl⟩ := hxy
    simpa using C.valid huv
  · rintro ⟨C⟩
    exact hnot ⟨Coloring.mk (fun v => C (e v)) fun {u v} huv =>
      C.valid (by rw [map_adj]; exact ⟨u, v, huv, rfl, rfl⟩)⟩
  · intro w
    obtain ⟨u, hu⟩ := hdeg (e.symm w)
    refine ⟨e u, ?_⟩
    rw [map_adj]
    exact ⟨e.symm w, u, hu, e.apply_symm_apply w, rfl⟩
  · intro x y hxy
    rw [map_adj] at hxy
    obtain ⟨u, v, huv, rfl, rfl⟩ := hxy
    obtain ⟨C⟩ := hedge u v huv
    refine ⟨Coloring.mk (fun w => C (e.symm w)) ?_⟩
    intro a b hab
    rw [deleteEdges_adj, map_adj] at hab
    obtain ⟨⟨u', v', huv', rfl, rfl⟩, hne⟩ := hab
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    apply C.valid
    rw [deleteEdges_adj]
    refine ⟨huv', ?_⟩
    intro heq
    apply hne
    rw [Set.mem_singleton_iff] at heq ⊢
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

lemma ncard_edgeSet_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W)
    [DecidableRel (G.map e.toEmbedding).Adj] :
    (G.map e.toEmbedding).edgeSet.ncard = G.edgeSet.ncard := by
  rw [← coe_edgeFinset, ← coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hdeg : ∀ v : V, (G.map e.toEmbedding).degree (e v) = G.degree v := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      neighborFinset_eq_filter, neighborFinset_eq_filter]
    refine card_bij (fun w _ => e.symm w) ?_ ?_ ?_
    · intro w hw
      rw [mem_filter] at hw ⊢
      refine ⟨mem_univ _, ?_⟩
      have hwadj := hw.2
      rw [map_adj] at hwadj
      obtain ⟨a, b, hab, ha, hb⟩ := hwadj
      have h1 : a = v := e.injective ha
      have h2 : b = e.symm w := by
        apply e.injective
        simpa using hb
      rwa [← h1, ← h2]
    · intro w₁ _ w₂ _ h
      exact e.symm.injective h
    · intro u hu
      rw [mem_filter] at hu
      refine ⟨e u, ?_, e.symm_apply_apply u⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [map_adj]
      exact ⟨v, u, hu.2, rfl, rfl⟩
  have hsum1 := sum_degrees_eq_twice_card_edges (G.map e.toEmbedding)
  have hsum2 := sum_degrees_eq_twice_card_edges G
  have hsum_eq : ∑ w : W, (G.map e.toEmbedding).degree w = ∑ v : V, G.degree v := by
    rw [← e.sum_comp]
    exact sum_congr rfl fun v _ => hdeg v
  omega

def joinSum {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | .inl x, .inl y => G₁.Adj x y
    | .inr x, .inr y => G₂.Adj x y
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only at h ⊢
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u <;> simp only at h
    · exact G₁.ne_of_adj h rfl
    · exact G₂.ne_of_adj h rfl⟩

lemma isKCritical_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : Erdos917.IsKCritical G k) : G.Colorable k :=
  chromaticNumber_le_iff_colorable.mp hG.1.1.le

lemma isKCritical_not_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hG : Erdos917.IsKCritical G k) : ¬ G.Colorable (k - 1) := by
  intro hc
  have hlt : (k - 1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (by omega : k - 1 < k)
  exact not_le_of_gt hlt (hG.1.1.symm.trans_le hc.chromaticNumber_le)

lemma isKCritical_nonempty {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hG : Erdos917.IsKCritical G k) : Nonempty V := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  exact isKCritical_not_colorable hk hG
    ⟨Coloring.mk (fun v => (IsEmpty.false v).elim) (fun {v} => (IsEmpty.false v).elim)⟩

lemma isKCritical_del_edge_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hG : Erdos917.IsKCritical G k) {u w : V} (huw : G.Adj u w) :
    (G.deleteEdges {s(u, w)}).Colorable (k - 1) := by
  have he : s(u, w) ∈ G.edgeSet := huw
  have hlt := hG.2 _ he
  unfold IsCriticalEdge IsCriticalEdges at hlt
  rw [hG.1.1] at hlt
  by_contra hnc
  exact not_lt_of_ge ((le_chromaticNumber_iff_not_colorable (by omega)).mpr hnc) hlt

lemma isKCritical_del_vert_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hG : Erdos917.IsKCritical G k) (v : V) :
    ∃ col : V → ℕ, (∀ x, x ≠ v → col x < k - 1) ∧
      ∀ x y, x ≠ v → y ≠ v → G.Adj x y → col x ≠ col y := by
  classical
  have hlt := hG.1.2 v
  unfold Subgraph.IsCriticalVertex Subgraph.IsCriticalVerts at hlt
  have htop_le : (⊤ : G.Subgraph).coe.chromaticNumber ≤ G.chromaticNumber := by
    obtain ⟨C⟩ := isKCritical_colorable hG
    rw [hG.1.1]
    exact (Colorable.chromaticNumber_le
      ⟨Coloring.mk (fun x => C x.val) (fun {a b} h => C.valid (by simpa using h))⟩)
  have hlt' : ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber < (k : ℕ∞) :=
    lt_of_lt_of_le hlt (htop_le.trans_eq hG.1.1)
  have hcol : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable (k - 1) := by
    by_contra hnc
    exact not_lt_of_ge ((le_chromaticNumber_iff_not_colorable (by omega)).mpr hnc) hlt'
  obtain ⟨C⟩ := hcol
  refine ⟨fun x => if hx : x ≠ v then (C ⟨x, by simp [hx]⟩).val else 0, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [dif_pos hx]
    exact (C _).isLt
  · intro x y hx hy hadj heq
    dsimp only at heq
    rw [dif_pos hx, dif_pos hy] at heq
    have hadj' : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Adj ⟨x, by simp [hx]⟩ ⟨y, by simp [hy]⟩ := by
      rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj]
      exact ⟨trivial, by simp [hx], trivial, by simp [hy], hadj⟩
    exact C.valid hadj' (Fin.ext heq)

def joinGraph {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    SimpleGraph (Fin (n₁ + n₂)) :=
  (joinSum G₁ G₂).map finSumFinEquiv.toEmbedding

lemma joinGraph_critical {n₁ n₂ k₁ k₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (h₁ : Erdos917.IsKCritical G₁ k₁) (h₂ : Erdos917.IsKCritical G₂ k₂) :
    Erdos917.IsKCritical (joinGraph G₁ G₂) (k₁ + k₂) := by
  classical
  obtain ⟨v₁₀⟩ := isKCritical_nonempty hk₁ h₁
  obtain ⟨v₂₀⟩ := isKCritical_nonempty hk₂ h₂
  refine isKCritical_transport (joinSum G₁ G₂) finSumFinEquiv (by omega) ?_ ?_ ?_ ?_
  · obtain ⟨C₁⟩ := isKCritical_colorable h₁
    obtain ⟨C₂⟩ := isKCritical_colorable h₂
    refine colorable_of _ (k₁ + k₂)
      (Sum.elim (fun x => (C₁ x).val) (fun y => k₁ + (C₂ y).val))
      (fun u => by
        cases u with
        | inl x => simp only [Sum.elim_inl]; have := (C₁ x).isLt; omega
        | inr y => simp only [Sum.elim_inr]; have := (C₂ y).isLt; omega)
      ?_
    intro u v huv
    rcases u with x | x <;> rcases v with y | y <;>
      simp only [joinSum, Sum.elim_inl, Sum.elim_inr] at huv ⊢
    · intro heq; exact C₁.valid huv (Fin.ext heq)
    · have := (C₁ x).isLt; omega
    · have := (C₁ y).isLt; omega
    · intro heq; exact C₂.valid huv (Fin.ext (by omega))
  · rintro ⟨C⟩
    let S₁ : Finset (Fin (k₁ + k₂ - 1)) := univ.image (fun x : Fin n₁ => C (.inl x))
    let S₂ : Finset (Fin (k₁ + k₂ - 1)) := univ.image (fun y : Fin n₂ => C (.inr y))
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      obtain ⟨x, _, rfl⟩ := mem_image.mp hc₁
      obtain ⟨y, _, hy⟩ := mem_image.mp hc₂
      exact C.valid (show (joinSum G₁ G₂).Adj (.inl x) (.inr y) from trivial) hy.symm
    have hcard : S₁.card + S₂.card ≤ k₁ + k₂ - 1 := by
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    by_cases hle₁ : S₁.card ≤ k₁ - 1
    · apply isKCritical_not_colorable hk₁ h₁
      let eqv := S₁.equivFin
      refine ⟨Coloring.mk (fun x => (eqv ⟨C (.inl x), mem_image_of_mem _ (mem_univ x)⟩).castLE hle₁) ?_⟩
      intro a b hab heq
      have hval := Fin.castLE_injective hle₁ heq
      have hsub := eqv.injective hval
      exact C.valid (show (joinSum G₁ G₂).Adj (.inl a) (.inl b) from hab) (congrArg Subtype.val hsub)
    · have hle₂ : S₂.card ≤ k₂ - 1 := by omega
      apply isKCritical_not_colorable hk₂ h₂
      let eqv := S₂.equivFin
      refine ⟨Coloring.mk (fun y => (eqv ⟨C (.inr y), mem_image_of_mem _ (mem_univ y)⟩).castLE hle₂) ?_⟩
      intro a b hab heq
      have hval := Fin.castLE_injective hle₂ heq
      have hsub := eqv.injective hval
      exact C.valid (show (joinSum G₁ G₂).Adj (.inr a) (.inr b) from hab) (congrArg Subtype.val hsub)
  · intro v
    cases v with
    | inl _ => exact ⟨.inr v₂₀, trivial⟩
    | inr _ => exact ⟨.inl v₁₀, trivial⟩
  · intro u w huw
    cases u <;> cases w <;> simp only [joinSum] at huw
    · rename_i x y
      obtain ⟨C₁⟩ := isKCritical_del_edge_colorable hk₁ h₁ huw
      obtain ⟨C₂⟩ := isKCritical_colorable h₂
      refine colorable_of _ (k₁ + k₂ - 1)
        (Sum.elim (fun a => (C₁ a).val) (fun b => (k₁ - 1) + (C₂ b).val))
        (fun z => by
          cases z with
          | inl a => simp only [Sum.elim_inl]; have := (C₁ a).isLt; omega
          | inr b => simp only [Sum.elim_inr]; have := (C₂ b).isLt; omega)
        ?_
      intro a b hab
      rw [deleteEdges_adj] at hab
      obtain ⟨hadj, hne⟩ := hab
      rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;>
        simp only [joinSum, Sum.elim_inl, Sum.elim_inr] at hadj ⊢
      · intro heq
        have hadj' : (G₁.deleteEdges {s(x, y)}).Adj a₁ b₁ := by
          rw [deleteEdges_adj]
          refine ⟨hadj, ?_⟩
          intro hs
          apply hne
          rw [Set.mem_singleton_iff] at hs ⊢
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        exact C₁.valid hadj' (Fin.ext heq)
      · have := (C₁ a₁).isLt; omega
      · have := (C₁ b₁).isLt; omega
      · intro heq; exact C₂.valid hadj (Fin.ext (by omega))
    · rename_i x y
      obtain ⟨c₁, hc₁_lt, hc₁_p⟩ := isKCritical_del_vert_colorable hk₁ h₁ x
      obtain ⟨c₂, hc₂_lt, hc₂_p⟩ := isKCritical_del_vert_colorable hk₂ h₂ y
      refine colorable_of _ (k₁ + k₂ - 1)
        (Sum.elim (fun a => if a = x then k₁ + k₂ - 2 else c₁ a)
          (fun b => if b = y then k₁ + k₂ - 2 else (k₁ - 1) + c₂ b))
        (fun z => by
          cases z with
          | inl a =>
            simp only [Sum.elim_inl]
            by_cases ha : a = x
            · simp [ha]; omega
            · simp [ha]; have := hc₁_lt a ha; omega
          | inr b =>
            simp only [Sum.elim_inr]
            by_cases hb : b = y
            · simp [hb]; omega
            · simp [hb]; have := hc₂_lt b hb; omega)
        ?_
      intro a b hab
      rw [deleteEdges_adj] at hab
      obtain ⟨hadj, hne⟩ := hab
      rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;>
        simp only [joinSum, Sum.elim_inl, Sum.elim_inr] at hadj ⊢
      · by_cases ha : a₁ = x
        · have hb : b₁ ≠ x := by rintro rfl; exact G₁.ne_of_adj hadj ha
          simp only [ha, hb, ↓reduceIte]; have := hc₁_lt b₁ hb; omega
        · by_cases hb : b₁ = x
          · simp only [ha, hb, ↓reduceIte]; have := hc₁_lt a₁ ha; omega
          · simp only [ha, hb, ↓reduceIte]; exact hc₁_p a₁ b₁ ha hb hadj
      · by_cases ha : a₁ = x
        · by_cases hb : b₂ = y
          · exfalso; exact hne (by subst ha hb; exact Set.mem_singleton _)
          · simp only [ha, hb, ↓reduceIte]; have := hc₂_lt b₂ hb; omega
        · by_cases hb : b₂ = y
          · simp only [ha, hb, ↓reduceIte]; have := hc₁_lt a₁ ha; omega
          · simp only [ha, hb, ↓reduceIte]; have := hc₁_lt a₁ ha; omega
      · by_cases ha : a₂ = y
        · by_cases hb : b₁ = x
          · exfalso; exact hne (by subst ha hb; rw [Sym2.eq_swap]; exact Set.mem_singleton _)
          · simp only [ha, hb, ↓reduceIte]; have := hc₁_lt b₁ hb; omega
        · by_cases hb : b₁ = x
          · simp only [ha, hb, ↓reduceIte]; have := hc₂_lt a₂ ha; omega
          · simp only [ha, hb, ↓reduceIte]; have := hc₁_lt b₁ hb; omega
      · by_cases ha : a₂ = y
        · have hb : b₂ ≠ y := by rintro rfl; exact G₂.ne_of_adj hadj ha
          simp only [ha, hb, ↓reduceIte]; have := hc₂_lt b₂ hb; omega
        · by_cases hb : b₂ = y
          · simp only [ha, hb, ↓reduceIte]; have := hc₂_lt a₂ ha; omega
          · simp only [ha, hb, ↓reduceIte]; intro heq; exact hc₂_p a₂ b₂ ha hb hadj (by omega)
    · rename_i y x
      rw [Sym2.eq_swap]
      obtain ⟨c₁, hc₁_lt, hc₁_p⟩ := isKCritical_del_vert_colorable hk₁ h₁ x
      obtain ⟨c₂, hc₂_lt, hc₂_p⟩ := isKCritical_del_vert_colorable hk₂ h₂ y
      refine colorable_of _ (k₁ + k₂ - 1)
        (Sum.elim (fun a => if a = x then k₁ + k₂ - 2 else c₁ a)
          (fun b => if b = y then k₁ + k₂ - 2 else (k₁ - 1) + c₂ b))
        (fun z => by
          cases z with
          | inl a =>
            simp only [Sum.elim_inl]
            by_cases ha : a = x
            · simp [ha]; omega
            · simp [ha]; have := hc₁_lt a ha; omega
          | inr b =>
            simp only [Sum.elim_inr]
            by_cases hb : b = y
            · simp [hb]; omega
            · simp [hb]; have := hc₂_lt b hb; omega)
        ?_
      intro a b hab
      rw [deleteEdges_adj] at hab
      obtain ⟨hadj, hne⟩ := hab
      rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;>
        simp only [joinSum, Sum.elim_inl, Sum.elim_inr] at hadj ⊢
      · by_cases ha : a₁ = x
        · have hb : b₁ ≠ x := by rintro rfl; exact G₁.ne_of_adj hadj ha
          simp only [ha, hb, ↓reduceIte]; have := hc₁_lt b₁ hb; omega
        · by_cases hb : b₁ = x
          · simp only [ha, hb, ↓reduceIte]; have := hc₁_lt a₁ ha; omega
          · simp only [ha, hb, ↓reduceIte]; exact hc₁_p a₁ b₁ ha hb hadj
      · by_cases ha : a₁ = x
        · by_cases hb : b₂ = y
          · exfalso; exact hne (by subst ha hb; exact Set.mem_singleton _)
          · simp only [ha, hb, ↓reduceIte]; have := hc₂_lt b₂ hb; omega
        · by_cases hb : b₂ = y
          · simp only [ha, hb, ↓reduceIte]; have := hc₁_lt a₁ ha; omega
          · simp only [ha, hb, ↓reduceIte]; have := hc₁_lt a₁ ha; omega
      · by_cases ha : a₂ = y
        · by_cases hb : b₁ = x
          · exfalso; exact hne (by subst ha hb; rw [Sym2.eq_swap]; exact Set.mem_singleton _)
          · simp only [ha, hb, ↓reduceIte]; have := hc₁_lt b₁ hb; omega
        · by_cases hb : b₁ = x
          · simp only [ha, hb, ↓reduceIte]; have := hc₂_lt a₂ ha; omega
          · simp only [ha, hb, ↓reduceIte]; have := hc₁_lt b₁ hb; omega
      · by_cases ha : a₂ = y
        · have hb : b₂ ≠ y := by rintro rfl; exact G₂.ne_of_adj hadj ha
          simp only [ha, hb, ↓reduceIte]; have := hc₂_lt b₂ hb; omega
        · by_cases hb : b₂ = y
          · simp only [ha, hb, ↓reduceIte]; have := hc₂_lt a₂ ha; omega
          · simp only [ha, hb, ↓reduceIte]; intro heq; exact hc₂_p a₂ b₂ ha hb hadj (by omega)
    · rename_i x y
      obtain ⟨C₁⟩ := isKCritical_colorable h₁
      obtain ⟨C₂⟩ := isKCritical_del_edge_colorable hk₂ h₂ huw
      refine colorable_of _ (k₁ + k₂ - 1)
        (Sum.elim (fun a => (C₁ a).val) (fun b => k₁ + (C₂ b).val))
        (fun z => by
          cases z with
          | inl a => simp only [Sum.elim_inl]; have := (C₁ a).isLt; omega
          | inr b => simp only [Sum.elim_inr]; have := (C₂ b).isLt; omega)
        ?_
      intro a b hab
      rw [deleteEdges_adj] at hab
      obtain ⟨hadj, hne⟩ := hab
      rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;>
        simp only [joinSum, Sum.elim_inl, Sum.elim_inr] at hadj ⊢
      · intro heq; exact C₁.valid hadj (Fin.ext heq)
      · have := (C₁ a₁).isLt; omega
      · have := (C₁ b₁).isLt; omega
      · intro heq
        have hadj' : (G₂.deleteEdges {s(x, y)}).Adj a₂ b₂ := by
          rw [deleteEdges_adj]
          refine ⟨hadj, ?_⟩
          intro hs
          apply hne
          rw [Set.mem_singleton_iff] at hs ⊢
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        exact C₂.valid hadj' (Fin.ext (by omega))

lemma joinGraph_ncard_edges {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    (joinGraph G₁ G₂).edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard + n₁ * n₂ := by
  classical
  unfold joinGraph
  rw [ncard_edgeSet_map, ← coe_edgeFinset, ← coe_edgeFinset, ← coe_edgeFinset,
    Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hdeg_inl : ∀ x : Fin n₁, (joinSum G₁ G₂).degree (.inl x) = G₁.degree x + n₂ := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      neighborFinset_eq_filter, neighborFinset_eq_filter]
    have hset : univ.filter (fun z : Fin n₁ ⊕ Fin n₂ => (joinSum G₁ G₂).Adj (.inl x) z) =
        ((univ.filter (fun y : Fin n₁ => G₁.Adj x y)).image Sum.inl) ∪ (univ.image Sum.inr) := by
      ext z
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_image]
      cases z <;> simp [joinSum]
    rw [hset, card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨_, _, rfl⟩ := mem_image.mp hz₁
    obtain ⟨_, _, h⟩ := mem_image.mp hz₂
    cases h
  have hdeg_inr : ∀ y : Fin n₂, (joinSum G₁ G₂).degree (.inr y) = n₁ + G₂.degree y := by
    intro y
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      neighborFinset_eq_filter, neighborFinset_eq_filter]
    have hset : univ.filter (fun z : Fin n₁ ⊕ Fin n₂ => (joinSum G₁ G₂).Adj (.inr y) z) =
        (univ.image Sum.inl) ∪ ((univ.filter (fun w : Fin n₂ => G₂.Adj y w)).image Sum.inr) := by
      ext z
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_image]
      cases z <;> simp [joinSum]
    rw [hset, card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨_, _, rfl⟩ := mem_image.mp hz₁
    obtain ⟨_, _, h⟩ := mem_image.mp hz₂
    cases h
  have h1 := sum_degrees_eq_twice_card_edges (joinSum G₁ G₂)
  have h2 := sum_degrees_eq_twice_card_edges G₁
  have h3 := sum_degrees_eq_twice_card_edges G₂
  have hsum : ∑ z : Fin n₁ ⊕ Fin n₂, (joinSum G₁ G₂).degree z =
      (∑ x : Fin n₁, (G₁.degree x + n₂)) + (∑ y : Fin n₂, (n₁ + G₂.degree y)) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · exact sum_congr rfl fun x _ => hdeg_inl x
    · exact sum_congr rfl fun y _ => hdeg_inr y
  rw [sum_add_distrib, sum_add_distrib] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hcomm : n₂ * n₁ = n₁ * n₂ := Nat.mul_comm n₂ n₁
  omega

end OMA.DiracJoin

open OMA.DiracJoin

theorem hH2 : OMA.R_Erdos917_erdos_917_variants_three_dvd_R1.H2 := by
  rintro k₁ k₂ n₁ n₂ e₁ e₂ hk₁ hk₂ ⟨G,hG,rfl⟩ ⟨H,hH,rfl⟩
  exact ⟨joinGraph G H, joinGraph_critical (by omega) (by omega) hG hH,
    joinGraph_ncard_edges G H⟩



namespace HilbertDB.E917Hajos

open Finset SimpleGraph

variable {n : ℕ}

/-- The old vertices. -/
def L : Fin n ↪ Fin (n + 5) :=
  ⟨Fin.castAdd 5, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] lemma L_val (u : Fin n) : (L u).val = u.val := rfl

/-- The `K_6` part: position `0` is `x`, positions `1, …, 5` are new vertices. -/
def Mf (x : Fin n) (a : Fin 6) : Fin (n + 5) :=
  if a.val = 0 then L x else ⟨n + a.val - 1, by have := a.isLt; omega⟩

lemma Mf_val (x : Fin n) (a : Fin 6) :
    (Mf x a).val = if a.val = 0 then x.val else n + a.val - 1 := by
  unfold Mf; split_ifs <;> simp

lemma Mf_inj (x : Fin n) : Function.Injective (Mf x) := by
  intro a b h
  have h' := congrArg Fin.val h
  rw [Mf_val, Mf_val] at h'
  have := x.isLt
  apply Fin.ext
  split_ifs at h' <;> omega

def M (x : Fin n) : Fin 6 ↪ Fin (n + 5) := ⟨Mf x, Mf_inj x⟩

lemma M_val (x : Fin n) (a : Fin 6) :
    (M x a).val = if a.val = 0 then x.val else n + a.val - 1 := Mf_val x a

lemma M_zero (x : Fin n) : M x 0 = L x := Fin.ext (by rw [M_val]; simp)

/-- `K_6` minus the edge `{0, 1}`. -/
def K6' : SimpleGraph (Fin 6) := (⊤ : SimpleGraph (Fin 6)).deleteEdges {s(0, 1)}

/-- The Hajós sum. -/
def H (G : SimpleGraph (Fin n)) (x y : Fin n) : SimpleGraph (Fin (n + 5)) :=
  (G.deleteEdges {s(x, y)}).map L ⊔ K6'.map (M x) ⊔ edge (L y) (M x 1)

lemma s_ne {α : Type*} {a b c d : α} :
    s(a, b) ≠ s(c, d) ↔ ¬((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  rw [Ne, Sym2.eq_iff]

lemma H_adj (G : SimpleGraph (Fin n)) (x y : Fin n) (p q : Fin (n + 5)) :
    (H G x y).Adj p q ↔
      (∃ u w, (G.Adj u w ∧ s(u, w) ≠ s(x, y)) ∧ L u = p ∧ L w = q) ∨
      (∃ a b : Fin 6, (a ≠ b ∧ s(a, b) ≠ s(0, 1)) ∧ M x a = p ∧ M x b = q) ∨
      ((p = L y ∧ q = M x 1 ∨ p = M x 1 ∧ q = L y) ∧ p ≠ q) := by
  simp only [H, K6', sup_adj, map_adj, deleteEdges_adj, top_adj, edge_adj,
    Set.mem_singleton_iff, or_assoc]

/- ### Colourings glued from a colouring of `G` and a colouring of the `K_6` part -/

def glue {β : Type*} (g : Fin n → β) (κ : Fin 6 → β) (p : Fin (n + 5)) : β :=
  if h : p.val < n then g ⟨p.val, h⟩ else κ ⟨p.val - n + 1, by have := p.isLt; omega⟩

lemma glue_L {β : Type*} (g : Fin n → β) (κ : Fin 6 → β) (u : Fin n) : glue g κ (L u) = g u := by
  unfold glue; rw [dif_pos (by simp)]; rfl

lemma glue_M {β : Type*} (x : Fin n) (g : Fin n → β) (κ : Fin 6 → β) (h0 : κ 0 = g x) (a : Fin 6) :
    glue g κ (M x a) = κ a := by
  by_cases ha : a.val = 0
  · have : a = 0 := Fin.ext ha
    subst this; rw [M_zero, glue_L, h0]
  · unfold glue
    have hv := M_val x a
    rw [if_neg ha] at hv
    rw [dif_neg (by omega)]
    congr 1; apply Fin.ext; simp only [hv]; omega

theorem glue_proper {β : Type*} (G : SimpleGraph (Fin n)) (x y : Fin n) (g : Fin n → β)
    (κ : Fin 6 → β) (h0 : κ 0 = g x) (bad : Fin (n + 5) → Fin (n + 5) → Prop)
    (ha : ∀ u w, G.Adj u w → s(u, w) ≠ s(x, y) → ¬ bad (L u) (L w) → g u ≠ g w)
    (hb : ¬ bad (L y) (M x 1) → ¬ bad (M x 1) (L y) → g y ≠ κ 1)
    (hc : ∀ a b : Fin 6, a ≠ b → s(a, b) ≠ s(0, 1) → ¬ bad (M x a) (M x b) → κ a ≠ κ b) :
    ∀ p q, (H G x y).Adj p q → ¬ bad p q → ¬ bad q p → glue g κ p ≠ glue g κ q := by
  intro p q hpq h1 h2
  rw [H_adj] at hpq
  rcases hpq with ⟨u, w, ⟨hG, hne⟩, rfl, rfl⟩ | ⟨a, b, ⟨hab, hne⟩, rfl, rfl⟩ |
    ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), -⟩
  · rw [glue_L, glue_L]; exact ha u w hG hne h1
  · rw [glue_M x g κ h0, glue_M x g κ h0]; exact hc a b hab hne h1
  · rw [glue_L, glue_M x g κ h0]; exact hb h1 h2
  · rw [glue_L, glue_M x g κ h0]; exact (hb h2 h1).symm

lemma colorable_of {V : Type*} (G' : SimpleGraph V) (c : V → Fin 5)
    (h : ∀ u w, G'.Adj u w → c u ≠ c w) : G'.Colorable 5 :=
  ⟨Coloring.mk c (fun hh => h _ _ hh)⟩

/- ### Colourings of the `K_6` part (finite checks) -/

/-- Reduction mod 5. -/
def c5 (k : ℕ) : Fin 5 := ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩

/-- `x` and `k₁` both get `α`, the others `α+1, …, α+4`. -/
def kA (α : Fin 5) (a : Fin 6) : Fin 5 := if a.val ≤ 1 then α else α + (c5 (a.val - 1))

theorem kA_ok : ∀ α : Fin 5, kA α 0 = α ∧ kA α 1 = α ∧
    ∀ a b : Fin 6, a ≠ b → ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) → kA α a ≠ kA α b := by
  decide +kernel

/-- Rank of `a` once `a'` and `b'` are merged. -/
def rk (a' b' a : Fin 6) : ℕ :=
  if a.val = max a'.val b'.val then min a'.val b'.val
  else if a.val < max a'.val b'.val then a.val else a.val - 1

/-- `a'` and `b'` share a colour; `x` gets `α` and `k₁` does not. -/
def kB (α : Fin 5) (a' b' a : Fin 6) : Fin 5 := α + (c5 (rk a' b' a))

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000 in
theorem kB_ok : ∀ α : Fin 5, ∀ a' b' : Fin 6, a' ≠ b' → ¬((a' = 0 ∧ b' = 1) ∨ (a' = 1 ∧ b' = 0)) →
    kB α a' b' 0 = α ∧ kB α a' b' 1 ≠ α ∧
    ∀ a b : Fin 6, a ≠ b → ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) →
      ¬((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) → kB α a' b' a ≠ kB α a' b' b := by
  decide +kernel

/-- Vertex `a'` is deleted; the others get distinct colours, `x` gets `α`, `k₁` does not. -/
def kV (α : Fin 5) (a' a : Fin 6) : Fin 5 :=
  α + (c5 (if a.val < a'.val then a.val else a.val - 1))

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000 in
theorem kV_ok : ∀ α : Fin 5, ∀ a' : Fin 6, a' ≠ 0 →
    kV α a' 0 = α ∧ (a' ≠ 1 → kV α a' 1 ≠ α) ∧
    ∀ a b : Fin 6, a ≠ b → ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) → a ≠ a' → b ≠ a' →
      kV α a' a ≠ kV α a' b := by
  decide +kernel

/-- `x` is deleted: `k₁` avoids `β`, the new vertices get distinct colours. -/
def kX (α β : Fin 5) (a : Fin 6) : Fin 5 := if a.val = 0 then α else β + (c5 a.val)

theorem kX_ok : ∀ α β : Fin 5, kX α β 0 = α ∧ kX α β 1 ≠ β ∧
    ∀ a b : Fin 6, a ≠ 0 → b ≠ 0 → a ≠ b → kX α β a ≠ kX α β b := by
  decide +kernel

/- ### Facts about the `6`-critical graph `G` -/

variable {G : SimpleGraph (Fin n)}

lemma col5_of_lt {V : Type*} {G' : SimpleGraph V} (h : G'.chromaticNumber < 6) :
    G'.Colorable 5 := by
  by_contra hc
  have h5 : ((5 : ℕ) : ℕ∞) < G'.chromaticNumber := by
    rw [← chromaticNumber_le_iff_colorable, not_le] at hc; exact hc
  have := Order.add_one_le_of_lt h5
  have h6 : (6 : ℕ∞) ≤ G'.chromaticNumber := by
    calc (6 : ℕ∞) = ((5 : ℕ) : ℕ∞) + 1 := by norm_num
      _ ≤ _ := this
  exact absurd h (not_lt.mpr h6)

lemma six_le_of_not {V : Type*} {G' : SimpleGraph V} (h : ¬ G'.Colorable 5) :
    6 ≤ G'.chromaticNumber := by
  have h5 : ¬ G'.chromaticNumber ≤ 5 := fun h' => h (chromaticNumber_le_iff_colorable.mp h')
  have := Order.add_one_le_of_lt (not_le.mp h5)
  calc (6 : ℕ∞) = 5 + 1 := by norm_num
    _ ≤ _ := this

lemma not_col (hG : Erdos917.IsKCritical G 6) : ¬ G.Colorable 5 := by
  intro h
  have h1 := chromaticNumber_le_iff_colorable.mpr h
  rw [hG.1.1] at h1
  norm_num at h1

lemma col6 (hG : Erdos917.IsKCritical G 6) : G.Colorable 6 :=
  chromaticNumber_le_iff_colorable.mp (by rw [hG.1.1])

lemma edge_col (hG : Erdos917.IsKCritical G 6) (e : Sym2 (Fin n)) (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).Colorable 5 := by
  have h := hG.2 e he
  unfold IsCriticalEdge IsCriticalEdges at h
  rw [hG.1.1] at h
  exact col5_of_lt (by exact_mod_cast h)

lemma vert_col (hG : Erdos917.IsKCritical G 6) (v : Fin n) :
    ∃ g : Fin n → Fin 5, ∀ u w, G.Adj u w → u ≠ v → w ≠ v → g u ≠ g w := by
  have h1 := hG.1.2 v
  unfold Subgraph.IsCriticalVertex Subgraph.IsCriticalVerts at h1
  have htop : (⊤ : G.Subgraph).coe.chromaticNumber ≤ 6 :=
    chromaticNumber_le_iff_colorable.mpr ((col6 hG).of_hom (Subgraph.topIso).toHom)
  obtain ⟨C⟩ := col5_of_lt (lt_of_lt_of_le h1 htop)
  refine ⟨fun u => if h : u = v then 0 else C ⟨u, by simp [h]⟩, ?_⟩
  intro u w huw hu hw
  simp only [dif_neg hu, dif_neg hw]
  apply C.valid
  rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj]
  exact ⟨by simp, by simpa using hu, by simp, by simpa using hw, huw⟩

lemma xy_col (hG : Erdos917.IsKCritical G 6) {x y : Fin n} (hxy : G.Adj x y) :
    ∃ g : Fin n → Fin 5, (∀ u w, G.Adj u w → s(u, w) ≠ s(x, y) → g u ≠ g w) ∧ g x = g y := by
  obtain ⟨C⟩ := edge_col hG s(x, y) (by simpa using hxy)
  have gp : ∀ u w, G.Adj u w → s(u, w) ≠ s(x, y) → C u ≠ C w := fun u w h hne =>
    C.valid (by rw [deleteEdges_adj]; exact ⟨h, by simpa using hne⟩)
  refine ⟨fun u => C u, gp, ?_⟩
  by_contra hne
  apply not_col hG
  refine colorable_of _ (fun u => C u) (fun u w h => ?_)
  by_cases he : s(u, w) = s(x, y)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact Ne.symm hne
  · exact gp u w h he

/- ### The Hajós sum is `6`-critical -/

variable {x y : Fin n}

lemma Ly_ne_M1 (x y : Fin n) : L y ≠ M x 1 := by
  intro h; have := congrArg Fin.val h; rw [M_val] at this; simp at this; omega

lemma L_eq_iff {u w : Fin n} : L u = L w ↔ u = w := L.injective.eq_iff

lemma M_eq_iff {a b : Fin 6} : M x a = M x b ↔ a = b := (M x).injective.eq_iff

theorem edge_crit (hG : Erdos917.IsKCritical G 6) (hxy : G.Adj x y) (e : Sym2 (Fin (n + 5)))
    (he : e ∈ (H G x y).edgeSet) : ((H G x y).deleteEdges {e}).Colorable 5 := by
  induction e using Sym2.ind with
  | h p q =>
  have hpq : (H G x y).Adj p q := he
  have wrap : ∀ (g : Fin n → Fin 5) (κ : Fin 6 → Fin 5), κ 0 = g x →
      (∀ u w, G.Adj u w → s(u, w) ≠ s(x, y) → s(L u, L w) ≠ s(p, q) → g u ≠ g w) →
      (s(L y, M x 1) ≠ s(p, q) → g y ≠ κ 1) →
      (∀ a b : Fin 6, a ≠ b → s(a, b) ≠ s(0, 1) → s(M x a, M x b) ≠ s(p, q) → κ a ≠ κ b) →
      ((H G x y).deleteEdges {s(p, q)}).Colorable 5 := by
    intro g κ h0 ha hb hc
    refine colorable_of _ (glue g κ) (fun u w h => ?_)
    rw [deleteEdges_adj] at h
    have hne : s(u, w) ≠ s(p, q) := by simpa using h.2
    exact glue_proper G x y g κ h0 (fun p' q' => s(p', q') = s(p, q)) ha (fun h1 _ => hb h1) hc
      u w h.1 hne (by rwa [Sym2.eq_swap])
  rw [H_adj] at hpq
  rcases hpq with ⟨u, w, ⟨hG', hne⟩, rfl, rfl⟩ | ⟨a, b, ⟨hab, hne⟩, rfl, rfl⟩ | ⟨hc', -⟩
  · obtain ⟨C⟩ := edge_col hG s(u, w) (by simpa using hG')
    have gp : ∀ u' w', G.Adj u' w' → s(u', w') ≠ s(u, w) → C u' ≠ C w' := fun u' w' h h' =>
      C.valid (by rw [deleteEdges_adj]; exact ⟨h, by simpa using h'⟩)
    have gxy : C x ≠ C y := gp x y hxy (Ne.symm hne)
    obtain ⟨k0, k1, kp⟩ := kA_ok (C x)
    apply wrap (fun z => C z) (kA (C x)) k0
    · intro u' w' h _ h2
      exact gp u' w' h (fun h3 => h2 (by simpa using congrArg (Sym2.map L) h3))
    · intro _; rw [k1]; exact Ne.symm gxy
    · intro a b hab hne' _; exact kp a b hab (s_ne.mp hne')
  · obtain ⟨g, gp, gxy⟩ := xy_col hG hxy
    obtain ⟨k0, k1, kp⟩ := kB_ok (g x) a b hab (s_ne.mp hne)
    apply wrap g (kB (g x) a b) k0
    · intro u' w' h h1 _; exact gp u' w' h h1
    · intro _; rw [← gxy]; exact Ne.symm k1
    · intro a' b' hab' hne' h3
      apply kp a' b' hab' (s_ne.mp hne')
      intro h4
      apply h3
      rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
  · obtain ⟨g, gp, _⟩ := xy_col hG hxy
    obtain ⟨k0, _, kp⟩ := kA_ok (g x)
    rcases hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply wrap g (kA (g x)) k0
      · intro u' w' h h1 _; exact gp u' w' h h1
      · intro h; exact absurd rfl h
      · intro a b hab hne' _; exact kp a b hab (s_ne.mp hne')
    · apply wrap g (kA (g x)) k0
      · intro u' w' h h1 _; exact gp u' w' h h1
      · intro h; exact absurd Sym2.eq_swap h
      · intro a b hab hne' _; exact kp a b hab (s_ne.mp hne')

theorem vert_crit (hG : Erdos917.IsKCritical G 6) (hxy : G.Adj x y) (v : Fin (n + 5)) :
    ((⊤ : (H G x y).Subgraph).deleteVerts {v}).coe.Colorable 5 := by
  have wrap : ∀ (g : Fin n → Fin 5) (κ : Fin 6 → Fin 5), κ 0 = g x →
      (∀ u w, G.Adj u w → s(u, w) ≠ s(x, y) → L u ≠ v → L w ≠ v → g u ≠ g w) →
      (L y ≠ v → M x 1 ≠ v → g y ≠ κ 1) →
      (∀ a b : Fin 6, a ≠ b → s(a, b) ≠ s(0, 1) → M x a ≠ v → M x b ≠ v → κ a ≠ κ b) →
      ((⊤ : (H G x y).Subgraph).deleteVerts {v}).coe.Colorable 5 := by
    intro g κ h0 ha hb hc
    refine colorable_of _ (fun z => glue g κ z.1) (fun z1 z2 hz => ?_)
    rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj] at hz
    obtain ⟨-, h1, -, h2, hadj⟩ := hz
    simp only [Set.mem_singleton_iff] at h1 h2
    exact glue_proper G x y g κ h0 (fun p q => p = v ∨ q = v)
      (fun u w hh1 hh2 hh3 => ha u w hh1 hh2 (fun e => hh3 (Or.inl e)) (fun e => hh3 (Or.inr e)))
      (fun hh1 _ => hb (fun e => hh1 (Or.inl e)) (fun e => hh1 (Or.inr e)))
      (fun a b hh1 hh2 hh3 => hc a b hh1 hh2 (fun e => hh3 (Or.inl e)) (fun e => hh3 (Or.inr e)))
      z1.1 z2.1 hadj (by rintro (h | h) <;> contradiction) (by rintro (h | h) <;> contradiction)
  by_cases hv : v.val < n
  · obtain ⟨u, rfl⟩ : ∃ u : Fin n, v = L u := ⟨⟨v.val, hv⟩, Fin.ext (by simp)⟩
    obtain ⟨g, gp⟩ := vert_col hG u
    have ha : ∀ u' w', G.Adj u' w' → s(u', w') ≠ s(x, y) → L u' ≠ L u → L w' ≠ L u →
        g u' ≠ g w' := fun u' w' h _ h1 h2 =>
      gp u' w' h (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
    by_cases hux : u = x
    · obtain ⟨k0, k1, kp⟩ := kX_ok (g x) (g y)
      apply wrap g (kX (g x) (g y)) k0 ha
      · intro _ _; exact Ne.symm k1
      · intro a b hab _ h1 h2
        refine kp a b (fun e => h1 ?_) (fun e => h2 ?_) hab
        · rw [e, M_zero, hux]
        · rw [e, M_zero, hux]
    · obtain ⟨k0, k1, kp⟩ := kA_ok (g x)
      apply wrap g (kA (g x)) k0 ha
      · intro h1 _
        rw [k1]
        by_cases huy : u = y
        · exact absurd (by rw [huy]) h1
        · exact Ne.symm (gp x y hxy (Ne.symm hux) (Ne.symm huy))
      · intro a b hab hne _ _; exact kp a b hab (s_ne.mp hne)
  · obtain ⟨a', ha0, rfl⟩ : ∃ a' : Fin 6, a' ≠ 0 ∧ v = M x a' := by
      refine ⟨⟨v.val - n + 1, by have := v.isLt; omega⟩, fun e => ?_, Fin.ext ?_⟩
      · have := congrArg Fin.val e; simp at this
      · rw [M_val]; show v.val = if v.val - n + 1 = 0 then x.val else n + (v.val - n + 1) - 1
        rw [if_neg (by omega)]; omega
    obtain ⟨g, gp, gxy⟩ := xy_col hG hxy
    obtain ⟨k0, k1, kp⟩ := kV_ok (g x) a' ha0
    apply wrap g (kV (g x) a') k0
    · intro u w h h1 _ _; exact gp u w h h1
    · intro _ h2
      rw [← gxy]
      exact Ne.symm (k1 (fun e => h2 (by rw [e])))
    · intro a b hab hne h1 h2
      exact kp a b hab (s_ne.mp hne) (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))

theorem H_not_col (hG : Erdos917.IsKCritical G 6) (hxy : G.Adj x y) : ¬ (H G x y).Colorable 5 := by
  rintro ⟨C⟩
  have hadjM : ∀ a b : Fin 6, a ≠ b → ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) →
      (H G x y).Adj (M x a) (M x b) := by
    intro a b hab h
    rw [H_adj]; right; left; exact ⟨a, b, ⟨hab, s_ne.mpr h⟩, rfl, rfl⟩
  let τ : Fin 5 → Fin 5 := fun j => C (M x j.succ)
  have hτ : Function.Injective τ := by
    intro i j h
    by_contra hij
    exact C.valid (hadjM i.succ j.succ (fun e => hij (Fin.succ_injective _ e))
      (fun h => h.elim (fun h => Fin.succ_ne_zero _ h.1) (fun h => Fin.succ_ne_zero _ h.2))) h
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hτ) (C (L x))
  have hj0 : j = 0 := by
    by_contra hj0
    refine C.valid (hadjM 0 j.succ (Fin.succ_ne_zero j).symm ?_) ?_
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hj0 (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
      · exact absurd h (by decide)
    · rw [M_zero]; exact hj.symm
  subst hj0
  have h1 : C (M x 1) = C (L x) := hj
  have hy1 : C (L y) ≠ C (M x 1) := by
    apply C.valid; rw [H_adj]; right; right; exact ⟨Or.inl ⟨rfl, rfl⟩, Ly_ne_M1 x y⟩
  apply not_col hG
  refine colorable_of _ (fun z => C (L z)) (fun u w h => ?_)
  by_cases he : s(u, w) = s(x, y)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← h1]; exact Ne.symm hy1
    · rw [← h1]; exact hy1
  · apply C.valid; rw [H_adj]; left; exact ⟨u, w, ⟨h, he⟩, rfl, rfl⟩

lemma colorable_six_of {V : Type*} {G' : SimpleGraph V} (u w : V)
    (h : (G'.deleteEdges {s(u, w)}).Colorable 5) : G'.Colorable 6 := by
  classical
  obtain ⟨C⟩ := h
  refine ⟨Coloring.mk (fun z => if z = u then (5 : Fin 6) else Fin.castSucc (C z)) ?_⟩
  intro a b hab
  have la := (C a).isLt; have lb := (C b).isLt
  by_cases ha : a = u <;> by_cases hb : b = u
  · exact absurd (ha.trans hb.symm) hab.ne
  · simp only [if_pos ha, if_neg hb]; intro e; have := congrArg Fin.val e; simp at this; omega
  · simp only [if_neg ha, if_pos hb]; intro e; have := congrArg Fin.val e; simp at this; omega
  · simp only [if_neg ha, if_neg hb]
    intro e
    apply C.valid _ (Fin.castSucc_injective _ e)
    rw [deleteEdges_adj]
    refine ⟨hab, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    tauto

theorem chromaticNumber_H (hG : Erdos917.IsKCritical G 6) (hxy : G.Adj x y) :
    (H G x y).chromaticNumber = 6 := by
  apply le_antisymm
  · have hedge : s(L y, M x 1) ∈ (H G x y).edgeSet := by
      show (H G x y).Adj _ _
      rw [H_adj]; right; right; exact ⟨Or.inl ⟨rfl, rfl⟩, Ly_ne_M1 x y⟩
    exact chromaticNumber_le_iff_colorable.mpr
      (colorable_six_of _ _ (edge_crit hG hxy _ hedge))
  · exact six_le_of_not (H_not_col hG hxy)

theorem isKCritical_H (hG : Erdos917.IsKCritical G 6) (hxy : G.Adj x y) :
    Erdos917.IsKCritical (H G x y) 6 := by
  refine ⟨⟨by rw [chromaticNumber_H hG hxy]; rfl, fun v => ?_⟩, fun e he => ?_⟩
  · unfold Subgraph.IsCriticalVertex Subgraph.IsCriticalVerts
    have htop : 6 ≤ (⊤ : (H G x y).Subgraph).coe.chromaticNumber :=
      six_le_of_not (fun h => H_not_col hG hxy (h.of_hom (Subgraph.topIso).symm.toHom))
    refine lt_of_lt_of_le ?_ htop
    exact lt_of_le_of_lt (chromaticNumber_le_iff_colorable.mpr (vert_crit hG hxy v)) (by norm_num)
  · unfold IsCriticalEdge IsCriticalEdges
    rw [chromaticNumber_H hG hxy]
    exact lt_of_le_of_lt (chromaticNumber_le_iff_colorable.mpr (edge_crit hG hxy e he))
      (by norm_num)

/- ### Counting edges -/

lemma K6'_ncard : K6'.edgeSet.ncard = 14 := by
  rw [K6', edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem (by simp)]
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
  simp; decide

theorem ncard_H (hxy : G.Adj x y) : (H G x y).edgeSet.ncard = G.edgeSet.ncard + 14 := by
  have hmem : s(x, y) ∈ G.edgeSet := by simpa using hxy
  have hpos : 0 < G.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem⟩
  rw [H, edgeSet_sup, edgeSet_sup, edgeSet_map, edgeSet_map, edgeSet_deleteEdges,
    edgeSet_edge_of_ne (Ly_ne_M1 x y)]
  have hd1 : Disjoint (L.sym2Map '' (G.edgeSet \ {s(x, y)})) ((M x).sym2Map '' K6'.edgeSet) := by
    rw [Set.disjoint_left]
    rintro z ⟨t, -, rfl⟩ ⟨t', ht', he⟩
    induction t using Sym2.ind with
    | h u w =>
    induction t' using Sym2.ind with
    | h a b =>
    have hab : a ≠ b := by
      intro e; subst e; simp [K6'] at ht'
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at he
    have hu := u.isLt; have hw := w.isLt
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := congrArg Fin.val h1; have e2 := congrArg Fin.val h2
      rw [M_val, L_val] at e1 e2
      exact hab (Fin.ext (by split_ifs at e1 e2 <;> omega))
    · have e1 := congrArg Fin.val h1; have e2 := congrArg Fin.val h2
      rw [M_val, L_val] at e1 e2
      exact hab (Fin.ext (by split_ifs at e1 e2 <;> omega))
  have hd2 : Disjoint (L.sym2Map '' (G.edgeSet \ {s(x, y)}) ∪ (M x).sym2Map '' K6'.edgeSet)
      {s(L y, M x 1)} := by
    rw [Set.disjoint_singleton_right]
    rintro (⟨t, -, ht⟩ | ⟨t, ht', ht⟩)
    · induction t using Sym2.ind with
      | h u w =>
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at ht
      have hu := u.isLt; have hw := w.isLt
      rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩
      · have e2 := congrArg Fin.val h2; rw [M_val, L_val] at e2; simp at e2; omega
      · have e1 := congrArg Fin.val h1; rw [M_val, L_val] at e1; simp at e1; omega
    · induction t using Sym2.ind with
      | h a b =>
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at ht
      have hne := hxy.ne
      rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩
      · have e1 := congrArg Fin.val h1; rw [M_val, L_val] at e1
        have hy := y.isLt
        split_ifs at e1
        · exact hne (Fin.ext e1)
        · omega
      · have e2 := congrArg Fin.val h2; rw [M_val, L_val] at e2
        have hy := y.isLt
        split_ifs at e2
        · exact hne (Fin.ext e2)
        · omega
  rw [Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ L.sym2Map.injective,
    Set.ncard_image_of_injective _ (M x).sym2Map.injective,
    Set.ncard_sdiff_singleton_of_mem hmem, K6'_ncard, Set.ncard_singleton]
  omega

/-- The Hajós step: from a `6`-critical graph on `n` vertices with `e` edges to one on `n + 5`
vertices with `e + 14` edges. -/
theorem hajos_K6 : ∀ n e : ℕ,
    (∃ G : SimpleGraph (Fin n), Erdos917.IsKCritical G 6 ∧ G.edgeSet.ncard = e) →
    (∃ G : SimpleGraph (Fin (n + 5)), Erdos917.IsKCritical G 6 ∧ G.edgeSet.ncard = e + 14) := by
  rintro n e ⟨G, hG, rfl⟩
  have : ∃ x y, G.Adj x y := by
    by_contra h
    push Not at h
    exact not_col hG (colorable_of G (fun _ => 0) (fun u w huw => absurd huw (h u w)))
  obtain ⟨x, y, hxy⟩ := this
  exact ⟨H G x y, isKCritical_H hG hxy, ncard_H hxy⟩

end HilbertDB.E917Hajos

theorem hH3 : OMA.R_Erdos917_erdos_917_variants_three_dvd_R1.H3 :=
  HilbertDB.E917Hajos.hajos_K6



open Filter Asymptotics

/-- The lower half of Erdős 917(ii): eventually `f_6(n) ≥ (1/4 - ε) n^2` for every `ε > 0`. -/
theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R2.H2 := by
  intro eps heps
  show ∀ᶠ n : ℕ in Filter.atTop, ((1 / 4 : ℝ) - eps) * (n : ℝ) ^ 2 ≤ (Erdos917.f 6 n : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (44 / eps)
  filter_upwards [Filter.eventually_ge_atTop (max 40 (N + 1))] with n hn
  have hn40 : 40 ≤ n := le_of_max_le_left hn
  have hnN : N + 1 ≤ n := le_of_max_le_right hn
  have hepsn : 44 < eps * (n : ℝ) := by
    have h1 : 44 / eps < (N : ℝ) := hN
    have h2 : (N : ℝ) ≤ (n : ℝ) := by
      have : N ≤ n := by omega
      exact_mod_cast this
    have h3 : 44 / eps < (n : ℝ) := lt_of_lt_of_le h1 h2
    have h4 := mul_lt_mul_of_pos_left h3 heps
    rwa [mul_div_cancel₀ 44 (ne_of_gt heps)] at h4
  have hlow := OMA.R_Erdos917_erdos_917_variants_three_dvd_R1.lower hH1 hH2 hH3 2 (by norm_num) n
    (by omega)
  have hlow' : (n : ℝ) ^ 2 - 10 * (n : ℝ) - 72 ≤ 4 * (Erdos917.f 6 n : ℝ) := by
    norm_num at hlow
    linarith
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmul : 44 * (n : ℝ) < eps * (n : ℝ) ^ 2 := by nlinarith [hepsn, hnR]
  nlinarith [hlow', hmul]
