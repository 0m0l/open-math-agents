import OMAReductions.R_wpc_dynamic_optimality_R1

/-!
# Reduction of `wpc-dynamic-optimality.R1.H2`

Discharges small universes (`n ≤ 3`) and single-request traces (`requests.length = 1`)
unconditionally via tree-size preservation under `splayUp` and the universal offline lower bound
`requests.length ≤ offlineCost`, then splits the remaining `n ≥ 4`, `requests.length ≥ 2`
instances into:
- `H1`: short request sequences (`2 ≤ requests.length ≤ n`), and
- `H2`: long request sequences (`n < requests.length`), where `n < offlineCost` eliminates the
  additive `+ n` initialization allowance to pure multiplicative `cost ≤ C * offlineCost`.
-/

namespace OMA.R_wpc_dynamic_optimality_R1_H2_R1

open OMA.S_wpc_dynamic_optimality

private def frameLen {α : Type} : Frame α → ℕ
  | .fromLeft _ right => 1 + right.inorder.length
  | .fromRight left _ => left.inorder.length + 1

private def framesLen {α : Type} : List (Frame α) → ℕ
  | [] => 0
  | f :: fs => frameLen f + framesLen fs

private lemma search_ancestors_lt {α : Type} [Ord α] (target : α) :
    ∀ (t : Tree α) (anc : List (Frame α)) (hit : SearchHit α),
      search target t anc = some hit →
        hit.ancestors.length < t.inorder.length + anc.length
  | .empty, _, _, h => by simp [search] at h
  | .node l k r, anc, hit, h => by
      simp only [search] at h
      cases hc : compare target k with
      | lt =>
        rw [hc] at h
        have ih := search_ancestors_lt target l (.fromLeft k r :: anc) hit h
        simp only [Tree.inorder, List.length_append, List.length_cons] at ih ⊢
        omega
      | eq =>
        rw [hc] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [Tree.inorder, List.length_append, List.length_cons]
        omega
      | gt =>
        rw [hc] at h
        have ih := search_ancestors_lt target r (.fromRight l k :: anc) hit h
        simp only [Tree.inorder, List.length_append, List.length_cons] at ih ⊢
        omega

private lemma search_len_eq {α : Type} [Ord α] (target : α) :
    ∀ (t : Tree α) (anc : List (Frame α)) (hit : SearchHit α),
      search target t anc = some hit →
        hit.left.inorder.length + 1 + hit.right.inorder.length + framesLen hit.ancestors =
          t.inorder.length + framesLen anc
  | .empty, _, _, h => by simp [search] at h
  | .node l k r, anc, hit, h => by
      simp only [search] at h
      cases hc : compare target k with
      | lt =>
        rw [hc] at h
        have ih := search_len_eq target l (.fromLeft k r :: anc) hit h
        simp only [Tree.inorder, List.length_append, List.length_cons, framesLen, frameLen] at ih ⊢
        omega
      | eq =>
        rw [hc] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [Tree.inorder, List.length_append, List.length_cons]
        omega
      | gt =>
        rw [hc] at h
        have ih := search_len_eq target r (.fromRight l k :: anc) hit h
        simp only [Tree.inorder, List.length_append, List.length_cons, framesLen, frameLen] at ih ⊢
        omega

private lemma splayUp_len_eq {α : Type} :
    ∀ (m : ℕ) (anc : List (Frame α)), anc.length ≤ m →
      ∀ (k : α) (l r : Tree α),
        (splayUp k l r anc).inorder.length =
          l.inorder.length + 1 + r.inorder.length + framesLen anc
  | _, [], _, k, l, r => by
      simp [splayUp, Tree.inorder, framesLen]
      omega
  | _, [.fromLeft p s], _, k, l, r => by
      simp [splayUp, Tree.inorder, framesLen, frameLen]
      omega
  | _, [.fromRight s p], _, k, l, r => by
      simp [splayUp, Tree.inorder, framesLen, frameLen]
      omega
  | m + 1, .fromLeft p s :: .fromLeft g u :: rest, hlen, k, l, r => by
      simp only [splayUp]
      have hrest : rest.length ≤ m := by simp at hlen; omega
      rw [splayUp_len_eq m rest hrest]
      simp [Tree.inorder, framesLen, frameLen]
      omega
  | m + 1, .fromRight s p :: .fromRight u g :: rest, hlen, k, l, r => by
      simp only [splayUp]
      have hrest : rest.length ≤ m := by simp at hlen; omega
      rw [splayUp_len_eq m rest hrest]
      simp [Tree.inorder, framesLen, frameLen]
      omega
  | m + 1, .fromLeft p s :: .fromRight u g :: rest, hlen, k, l, r => by
      simp only [splayUp]
      have hrest : rest.length ≤ m := by simp at hlen; omega
      rw [splayUp_len_eq m rest hrest]
      simp [Tree.inorder, framesLen, frameLen]
      omega
  | m + 1, .fromRight s p :: .fromLeft g u :: rest, hlen, k, l, r => by
      simp only [splayUp]
      have hrest : rest.length ≤ m := by simp at hlen; omega
      rw [splayUp_len_eq m rest hrest]
      simp [Tree.inorder, framesLen, frameLen]
      omega

private lemma splayCost_le {α : Type} [Ord α] :
    ∀ (requests : List α) (t : Tree α) (cost : ℕ),
      splayCost requests t = some cost →
        cost ≤ (2 * t.inorder.length - 1) * requests.length
  | [], t, cost, h => by
      simp [splayCost] at h
      omega
  | target :: rest, t, cost, h => by
      simp only [splayCost, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨hit, hsearch, rem, hrem, hcost⟩
      have hcost_eq : 1 + 2 * hit.ancestors.length + rem = cost := by
        simpa using hcost
      have hanc : hit.ancestors.length < t.inorder.length := by
        simpa using search_ancestors_lt target t [] hit hsearch
      have hnext_len :
          (splayUp hit.key hit.left hit.right hit.ancestors).inorder.length = t.inorder.length := by
        rw [splayUp_len_eq hit.ancestors.length hit.ancestors le_rfl]
        simpa [framesLen] using search_len_eq target t [] hit hsearch
      have ih := splayCost_le rest (splayUp hit.key hit.left hit.right hit.ancestors) rem hrem
      rw [hnext_len] at ih
      have hstep : 1 + 2 * hit.ancestors.length ≤ 2 * t.inorder.length - 1 := by omega
      simp only [List.length_cons]
      have hmul : (2 * t.inorder.length - 1) * (rest.length + 1) =
          (2 * t.inorder.length - 1) * rest.length + (2 * t.inorder.length - 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      omega

private lemma offlineRun_length_le {α : Type} [Ord α] {t : Tree α} {reqs : List α} {c : ℕ}
    (h : OfflineRun t reqs c) : reqs.length ≤ c := by
  induction h with
  | done _ => simp
  | rotate _ _ ih => omega
  | access _ _ ih => simp; omega

/-- Dynamic optimality on short request sequences (`2 ≤ requests.length ≤ n`) for `n ≥ 4`. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ), 4 ≤ n →
      ∀ (initial : Tree (Fin n)) (requests : List (Fin n)),
        IsBST initial → 2 ≤ requests.length → requests.length ≤ n →
          ∀ (cost : ℕ), splayCost requests initial = some cost →
            ∀ (offlineInitial : Tree (Fin n)) (offlineCost : ℕ),
              IsBST offlineInitial → OfflineRun offlineInitial requests offlineCost →
                cost ≤ C * (offlineCost + n)

/-- Pure multiplicative dynamic optimality (without the additive `+ n` term) on long request
sequences (`n < requests.length`) for `n ≥ 4`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ), 4 ≤ n →
      ∀ (initial : Tree (Fin n)) (requests : List (Fin n)),
        IsBST initial → n < requests.length →
          ∀ (cost : ℕ), splayCost requests initial = some cost →
            ∀ (offlineInitial : Tree (Fin n)) (offlineCost : ℕ),
              IsBST offlineInitial → OfflineRun offlineInitial requests offlineCost →
                cost ≤ C * offlineCost

theorem main : H1 → H2 → OMA.R_wpc_dynamic_optimality_R1.H2 := by
  rintro ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩
  refine ⟨max 5 (max C₁ C₂), by omega, ?_⟩
  intro n hn initial requests hbst hne cost hcost offlineInitial offlineCost hoffBst hoffRun
  have hlen_init : initial.inorder.length = n := by
    rw [hbst, List.length_finRange]
  have hbound : cost ≤ (2 * n - 1) * requests.length := by
    have h := splayCost_le requests initial cost hcost
    rwa [hlen_init] at h
  have hoff_lb : requests.length ≤ offlineCost := offlineRun_length_le hoffRun
  have hC5 : 5 ≤ max 5 (max C₁ C₂) := le_max_left _ _
  have hC1 : C₁ ≤ max 5 (max C₁ C₂) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2 : C₂ ≤ max 5 (max C₁ C₂) := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hn3 : n ≤ 3
  · have h5 : cost ≤ 5 * requests.length := by
      have hcoeff : 2 * n - 1 ≤ 5 := by omega
      exact le_trans hbound (Nat.mul_le_mul_right _ hcoeff)
    have h5' : cost ≤ 5 * (offlineCost + n) := by omega
    exact le_trans h5' (Nat.mul_le_mul_right _ hC5)
  · have hn4 : 4 ≤ n := by omega
    by_cases hreq1 : requests.length ≤ 1
    · have hreq_eq : requests.length = 1 := by
        cases requests with
        | nil => exact absurd rfl hne
        | cons _ _ => simp at hreq1; simp [hreq1]
      rw [hreq_eq, Nat.mul_one] at hbound
      have h5' : cost ≤ 5 * (offlineCost + n) := by omega
      exact le_trans h5' (Nat.mul_le_mul_right _ hC5)
    · have hreq2 : 2 ≤ requests.length := by omega
      by_cases hshort : requests.length ≤ n
      · exact le_trans (h1 n hn4 initial requests hbst hreq2 hshort cost hcost
          offlineInitial offlineCost hoffBst hoffRun) (Nat.mul_le_mul_right _ hC1)
      · have hlong : n < requests.length := by omega
        have hc2 := h2 n hn4 initial requests hbst hlong cost hcost
          offlineInitial offlineCost hoffBst hoffRun
        have hstep1 : C₂ * offlineCost ≤ C₂ * (offlineCost + n) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        exact le_trans (le_trans hc2 hstep1) (Nat.mul_le_mul_right _ hC2)

end OMA.R_wpc_dynamic_optimality_R1_H2_R1
