import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.Hall.Basic

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1` (`k_4 ∈ {1, 2}`, Fano `K_7`, Stage 2 `k = 8` engine)

Runs `close_fano_stage2_k8` to reduce `H2` to Stage 1 (`∃ col0 : Block13 → Fin 8` properly coloring
`EQQ` disjoint from `S`), split into 3 subcases:
- `H1`: `b₂ ∉ C` (`k_4 = 1`);
- `H2`: `b₂ ∈ C ∧ (3 ≤ |W_hi| ∨ ∀ D ∈ L_3 \ C, (D ∩ b₁).Nonempty ∧ (D ∩ b₂).Nonempty)` (`k_4 = 2` Case 1 / Hall-fail);
- `H3`: `b₂ ∈ C ∧ |W_hi| ≤ 2 ∧ ∀ c : Fin 7, |Ext_c| ≤ 1` (`k_4 = 2` Case 2 / Hall-pass).
-/

section DecidableArith

open Finset

private def k8_bd_k4_1 (a0 a1 a2 in_s sc r : ℕ) : ℕ :=
  let a := a0 + a1 + a2
  let d4 := if 2 + (1 - in_s) ≤ 5 - a then 0 else 2 + (1 - in_s) - (5 - a)
  let eFav := if a = 5 then 0 else if a = 4 then 1 else if a = 3 then 3 else 6
  let f1 := 3 * r + eFav + a * r - (a1 + in_s + d4)
  let f2 := 3 * r + min 6 (min r (a1 + 2 * a2 + 5 * (5 - a))) +
    min ((a0 - (if in_s = 1 ∧ sc = 0 then 1 else 0)) * min 3 r +
         (if in_s = 1 ∧ sc = 0 then min 2 (r - 1) else 0) +
         (a1 - (if in_s = 1 ∧ sc = 1 then 1 else 0)) * min 2 (r - 1) +
         (if in_s = 1 ∧ sc = 1 then min 1 (r - 2) else 0) + a2)
        (a * r - (a1 + in_s + d4))
  min f1 f2

private def k8_ok_k4_1 (a0 a1 a2 in_s sc r : ℕ) : Bool :=
  let a := a0 + a1 + a2
  let d4 := if 2 + (1 - in_s) ≤ 5 - a then 0 else 2 + (1 - in_s) - (5 - a)
  let valid :=
    (1 ≤ r) && (r ≤ 7) && (1 ≤ a) && (a ≤ 5) && (in_s ≤ 1) && (sc ≤ 1) &&
    (in_s != 0 || a < 5) &&
    (!(in_s == 1 && sc == 0) || 1 ≤ a0) &&
    (!(in_s == 1 && sc == 1) || 1 ≤ a1) &&
    (r != 1 || a1 + in_s + d4 == 0) &&
    (!(r ≤ 2 && in_s == 1 && sc == 1))
  if !valid then true else
    let bd := k8_bd_k4_1 a0 a1 a2 in_s sc r
    (bd ≤ 7 * r) &&
    (bd < 6 * r + max 2 (a0 + 1)) &&
    (a0 != 0 || bd < 6 * r + 1) &&
    (bd ≤ 6 * r + 3) &&
    (bd < 6 * r + 3 || a1 == 0)

private lemma k8_ok_k4_1_all :
    (List.range 6).all (fun a0 =>
      (List.range (6 - a0)).all (fun a1 =>
        (List.range (6 - a0 - a1)).all (fun a2 =>
          (List.range 2).all (fun in_s =>
            (List.range 2).all (fun sc =>
              (List.range 8).all (fun r => k8_ok_k4_1 a0 a1 a2 in_s sc r)))))) = true := by decide

private lemma k8_ok_k4_1_of_le (a0 a1 a2 in_s sc r : ℕ)
    (ha : a0 + a1 + a2 ≤ 5) (hins : in_s ≤ 1) (hsc : sc ≤ 1) (hr : r ≤ 7) :
    k8_ok_k4_1 a0 a1 a2 in_s sc r = true := by
  have h := k8_ok_k4_1_all
  simp only [List.all_eq_true, List.mem_range] at h
  exact h a0 (by omega) a1 (by omega) a2 (by omega) in_s (by omega) sc (by omega) r (by omega)

private def k8_bd_k4_2 (hf : Bool) (a0 a1 a2 in_s sc r : ℕ) : ℕ :=
  let a := a0 + a1 + a2
  let eFav := if a = 4 then 1 else if a = 3 then 3 else 6
  let f1 := 3 * r + eFav + a * r - (a1 + in_s)
  let f2 := 3 * r +
    min 6 (min (r + (if hf = true ∧ ¬ (r = 1 ∧ 3 ≤ a) then 1 else 0))
      (a1 + 2 * a2 + 5 * ((4 - a) - (if 1 ≤ a0 ∧ in_s = 0 then 1 else 0)) + 1)) +
    min ((a0 - (if in_s = 1 ∧ sc = 0 then 1 else 0)) * min 3 r +
         (if in_s = 1 ∧ sc = 0 then min 2 (r - 1) else 0) +
         (a1 - (if in_s = 1 ∧ sc = 1 then 1 else 0)) * min 2 (r - 1) +
         (if in_s = 1 ∧ sc = 1 then min 1 (r - 2) else 0) + a2)
        (a * r - (a1 + in_s))
  min f1 f2

private def k8_ok_k4_2 (hf : Bool) (a0 a1 a2 in_s sc r : ℕ) : Bool :=
  let a := a0 + a1 + a2
  let valid :=
    (1 ≤ r) && (r ≤ 7) && (1 ≤ a) && (a ≤ 4) && (in_s ≤ 1) && (sc ≤ 1) &&
    (in_s != 0 || a < 4) &&
    (!(in_s == 1 && sc == 0) || 1 ≤ a0) &&
    (!(in_s == 1 && sc == 1) || 1 ≤ a1) &&
    (!(in_s == 1 && sc == 1) || a0 == 0) &&
    (r != 1 || a1 + in_s == 0) &&
    (!(r ≤ 2 && in_s == 1 && sc == 1))
  if !valid then true else
    let bd := k8_bd_k4_2 hf a0 a1 a2 in_s sc r
    (bd ≤ 7 * r) &&
    (bd < 6 * r + max 2 (a0 + 1)) &&
    (a0 != 0 || bd < 6 * r + 1 || (r == 1 && a1 == 0 && in_s == 0)) &&
    (bd ≤ 6 * r + 3) &&
    (bd < 6 * r + 3 || a1 == 0)

private lemma k8_ok_k4_2_all :
    ([false, true] : List Bool).all (fun hf =>
      (List.range 5).all (fun a0 =>
        (List.range (5 - a0)).all (fun a1 =>
          (List.range (5 - a0 - a1)).all (fun a2 =>
            (List.range 2).all (fun in_s =>
              (List.range 2).all (fun sc =>
                (List.range 8).all (fun r => k8_ok_k4_2 hf a0 a1 a2 in_s sc r))))))) = true := by decide

private lemma k8_ok_k4_2_of_le (hf : Bool) (a0 a1 a2 in_s sc r : ℕ)
    (ha : a0 + a1 + a2 ≤ 4) (hins : in_s ≤ 1) (hsc : sc ≤ 1) (hr : r ≤ 7) :
    k8_ok_k4_2 hf a0 a1 a2 in_s sc r = true := by
  have h := k8_ok_k4_2_all
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at h
  exact h hf (by cases hf <;> simp) a0 (by omega) a1 (by omega) a2 (by omega) in_s (by omega) sc (by omega) r (by omega)

end DecidableArith

section

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

lemma star_acyclic (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Block13) (s : Fin 13)
    (hstar : ∀ e ∈ E, e ⊆ T → s ∈ e) :
    ∀ B ⊆ T, B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨y, hyB⟩
  by_cases hex : ∃ x ∈ B, x ≠ s
  · obtain ⟨x, hxB, hxs⟩ := hex
    refine ⟨x, hxB, ?_⟩
    have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, s}} := by
      intro e he
      obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
      have hse : s ∈ e := hstar e heE (heB.trans hBT)
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hse))
        (by rw [card_pair hxs, hE2 e heE])).symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    refine ⟨y, hyB, ?_⟩
    have hB1 : B.card ≤ 1 := (card_le_card (show B ⊆ {s} from fun z hz => mem_singleton.mpr (hex z hz))).trans (by simp)
    have h0 : (E.filter fun e => y ∈ e ∧ e ⊆ B).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      have := (card_le_card (mem_filter.mp he).2.2).trans hB1
      rw [hE2 e (mem_filter.mp he).1] at this; omega
    omega

/-- Generic peeling lemma for proper list-edge-coloring of `Block13` edges in `Fin k`. -/
lemma peel_list_edge_color_k {k : ℕ} (hk : 0 < k)
    (E : Finset Block13) (L : Block13 → Finset (Fin k))
    (hpeel : ∀ R ⊆ E, R.Nonempty →
      ∃ e ∈ R, ((R.erase e).filter fun e' => (e ∩ e').Nonempty).card < (L e).card) :
    ∃ col : Block13 → Fin k,
      (∀ e ∈ E, col e ∈ L e) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
  suffices h : ∀ n : ℕ, ∀ R : Finset Block13, R ⊆ E → R.card = n →
      ∃ col : Block13 → Fin k,
        (∀ e ∈ R, col e ∈ L e) ∧
        (∀ e₁ ∈ R, ∀ e₂ ∈ R, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) from
    h E.card E (Subset.refl E) rfl
  intro n
  induction n with
  | zero =>
    intro R _ hR0
    have hRe : R = ∅ := card_eq_zero.mp hR0
    exact ⟨fun _ => ⟨0, hk⟩, fun _ h => absurd (hRe ▸ h) (notMem_empty _),
      fun _ h => absurd (hRe ▸ h) (notMem_empty _)⟩
  | succ n ih =>
    intro R hRE hRn
    have hRne : R.Nonempty := card_pos.mp (by omega)
    obtain ⟨e0, he0R, hlt⟩ := hpeel R hRE hRne
    have hR'sub : R.erase e0 ⊆ E := (erase_subset _ _).trans hRE
    have hR'card : (R.erase e0).card = n := by rw [card_erase_of_mem he0R, hRn]; omega
    obtain ⟨col0, hcol0L, hcol0p⟩ := ih (R.erase e0) hR'sub hR'card
    let nbrs := (R.erase e0).filter fun e' => (e0 ∩ e').Nonempty
    let used : Finset (Fin k) := nbrs.image col0
    have hused_lt : used.card < (L e0).card := card_image_le.trans_lt hlt
    have hex_c : ∃ c ∈ L e0, c ∉ used := by
      by_contra hall; push Not at hall
      have := card_le_card (show L e0 ⊆ used from hall); omega
    obtain ⟨c0, hc0L, hc0u⟩ := hex_c
    refine ⟨fun e => if e = e0 then c0 else col0 e, fun e he => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
    · dsimp only
      by_cases heq : e = e0
      · subst heq; rw [if_pos rfl]; exact hc0L
      · rw [if_neg heq]; exact hcol0L e (mem_erase.mpr ⟨heq, he⟩)
    · dsimp only
      by_cases h1e : e₁ = e0
      · subst h1e
        have h2e : e₂ ≠ e₁ := hne.symm
        rw [if_pos rfl, if_neg h2e]
        intro hc; exact hc0u (hc ▸ mem_image_of_mem col0 (mem_filter.mpr ⟨mem_erase.mpr ⟨h2e, h2⟩, hint⟩))
      · by_cases h2e : e₂ = e0
        · subst h2e
          rw [if_neg h1e, if_pos rfl]
          intro hc
          have hint' : (e₂ ∩ e₁).Nonempty := by rwa [inter_comm]
          exact hc0u (hc.symm ▸ mem_image_of_mem col0 (mem_filter.mpr ⟨mem_erase.mpr ⟨h1e, h1⟩, hint'⟩))
        · rw [if_neg h1e, if_neg h2e]
          exact hcol0p e₁ (mem_erase.mpr ⟨h1e, h1⟩) e₂ (mem_erase.mpr ⟨h2e, h2⟩) hne hint

/-- Every pair inside the Fano plane `F` is covered by `C`, so no 2-block lies inside `F`. -/
lemma fano_pair_covered_by_C (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    (∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∃ B ∈ C, u ∈ B ∧ v ∈ B) ∧
    (∀ e ∈ L, e.card = 2 → ¬ e ⊆ F) := by
  intro F
  have hCL_L : C ⊆ L := hCL.trans (filter_subset _ _)
  have hpair : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∃ B ∈ C, u ∈ B ∧ v ∈ B := fun u hu v hv huv => by
    let Cu := C.filter fun B => u ∈ B
    have hu3 : Cu.card = 3 := (mem_filter.mp hu).2
    have hpw : (Cu : Set Block13).PairwiseDisjoint (fun B => (B ∩ F).erase u) := fun a ha b hb hne =>
      disjoint_left.mpr fun w hwa hwb => by
        have hsub : ({u, w} : Block13) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hwa).2).1, (mem_inter.mp (mem_erase.mp hwb).2).1⟩))
        have hle := (card_le_card hsub).trans (hlin a (hCL_L (mem_filter.mp ha).1) b (hCL_L (mem_filter.mp hb).1) hne)
        rw [card_pair (mem_erase.mp hwa).1.symm] at hle; omega
    have hsub : (Cu.biUnion fun B => (B ∩ F).erase u) ⊆ F.erase u := biUnion_subset.mpr fun B _ w hw =>
      mem_erase.mpr ⟨(mem_erase.mp hw).1, (mem_inter.mp (mem_erase.mp hw).2).2⟩
    have hcard : (Cu.biUnion fun B => (B ∩ F).erase u).card = 6 := by
      rw [card_biUnion hpw]
      calc ∑ B ∈ Cu, ((B ∩ F).erase u).card
          = ∑ _B ∈ Cu, 2 := sum_congr rfl fun B hB => by
              rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hB).2, hu⟩), hBF3 B (mem_filter.mp hB).1]
        _ = 6 := by rw [sum_const, smul_eq_mul, hu3]
    have heq : (Cu.biUnion fun B => (B ∩ F).erase u) = F.erase u :=
      eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu, hF7, hcard])
    have hvin : v ∈ Cu.biUnion fun B => (B ∩ F).erase u := heq.symm ▸ mem_erase.mpr ⟨huv.symm, hv⟩
    obtain ⟨B, hBCu, hvB⟩ := mem_biUnion.mp hvin
    exact ⟨B, (mem_filter.mp hBCu).1, (mem_filter.mp hBCu).2, (mem_inter.mp (mem_erase.mp hvB).2).1⟩
  refine ⟨hpair, fun e heL he2 hsub => ?_⟩
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
  obtain ⟨B, hBC, huB, hvB⟩ := hpair u (hsub (mem_insert_self _ _)) v (hsub (mem_insert_of_mem (mem_singleton_self _))) huv
  have hBge3 := (mem_filter.mp (hCL hBC)).2
  have hne : ({u, v} : Block13) ≠ B := fun h => by rw [← h, card_pair huv] at hBge3; omega
  have hle := (card_le_card (show ({u, v} : Block13) ⊆ {u, v} ∩ B from
    insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, huB⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hvB⟩)))).trans
    (hlin _ heL B (hCL_L hBC) hne)
  rw [card_pair huv] at hle; omega

set_option maxHeartbeats 2400000 in
/-- Exact `Q`-degree and `QF`-degree identities for every `u ∈ Q` in a Fano `K_7` linear space with `b.card ≤ 4`. -/
lemma fano_q_deg_identities (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (u : Fin 13)
    (huQ : u ∈ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    let Q := Finset.univ \ F
    let L3 := L.filter fun b => 3 ≤ b.card
    let Ext := L3 \ C
    let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
    let EQF := L.filter fun e => e.card = 2 ∧ ¬ e ⊆ Q ∧ ¬ e ⊆ F
    ((EQQ.filter fun e => u ∈ e).card +
      (Ext.filter fun b => u ∈ b).card +
      (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card +
      (Ext.filter fun b => u ∈ b ∧ b.card = 4).card = 5) ∧
    ((EQF.filter fun e => u ∈ e).card +
      (Ext.filter fun b => u ∈ b ∧ ¬ b ⊆ Q).card +
      3 * (C.filter fun b => u ∈ b).card = 7) := by
  intro F Q L3 Ext EQQ EQF
  have hQ6 : Q.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  have huNotF : u ∉ F := (mem_sdiff.mp huQ).2
  let Bu := L.filter fun b => u ∈ b
  -- Split Bu into B2Q, B2F, BC, BExt
  let B2Q := EQQ.filter fun e => u ∈ e
  let B2F := EQF.filter fun e => u ∈ e
  let BC := C.filter fun b => u ∈ b
  let BExt := Ext.filter fun b => u ∈ b
  have hpart_b : ∀ b : Block13, (b ∩ Q).card + (b ∩ F).card = b.card := fun b => by
    have hdj : Disjoint (b ∩ Q) (b ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (b ∩ Q) ∪ (b ∩ F) = b := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    rw [← card_union_of_disjoint hdj, hun]
  have hsubQ_iff : ∀ b : Block13, b ⊆ Q ↔ (b ∩ F).card = 0 := fun b => by
    rw [card_eq_zero]
    constructor
    · intro hsub; ext x; simp only [mem_inter, notMem_empty, iff_false]
      rintro ⟨hxb, hxF⟩; exact (mem_sdiff.mp (hsub hxb)).2 hxF
    · intro h0 x hxb; refine mem_sdiff.mpr ⟨mem_univ x, fun hxF => ?_⟩
      exact notMem_empty x (h0 ▸ mem_inter.mpr ⟨hxb, hxF⟩)
  -- Helper: partition Bu = B2Q ∪ B2F ∪ BC ∪ BExt
  have hdj_2Q_2F : Disjoint B2Q B2F := disjoint_left.mpr fun e h1 h2 =>
    (mem_filter.mp (mem_filter.mp h2).1).2.2.1 (mem_filter.mp (mem_filter.mp h1).1).2.2
  have hdj_C_Ext : Disjoint BC BExt := disjoint_left.mpr fun b h1 h2 =>
    (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
  have hdj_2_3 : Disjoint (B2Q ∪ B2F) (BC ∪ BExt) := disjoint_left.mpr fun b h1 h2 => by
    have h2c : b.card = 2 := by
      rcases mem_union.mp h1 with ha | hb
      · exact (mem_filter.mp (mem_filter.mp ha).1).2.1
      · exact (mem_filter.mp (mem_filter.mp hb).1).2.1
    have h3c : 3 ≤ b.card := by
      rcases mem_union.mp h2 with ha | hb
      · exact (mem_filter.mp (hCL (mem_filter.mp ha).1)).2
      · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hb).1).1).2
    omega
  have hBu_eq : Bu = (B2Q ∪ B2F) ∪ (BC ∪ BExt) := by
    ext b; simp only [Bu, B2Q, B2F, BC, BExt, EQQ, EQF, Ext, L3, mem_union, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hbL, hub⟩
      have hge2 := hsize b hbL
      by_cases hc2 : b.card = 2
      · by_cases hsubQ : b ⊆ Q
        · exact Or.inl (Or.inl ⟨⟨hbL, hc2, hsubQ⟩, hub⟩)
        · exact Or.inl (Or.inr ⟨⟨hbL, hc2, hsubQ, fun hF => huNotF (hF hub)⟩, hub⟩)
      · have hge3 : 3 ≤ b.card := by omega
        by_cases hC : b ∈ C
        · exact Or.inr (Or.inl ⟨hC, hub⟩)
        · exact Or.inr (Or.inr ⟨⟨⟨hbL, hge3⟩, hC⟩, hub⟩)
    · rintro ((⟨⟨hbL, _, _⟩, hub⟩ | ⟨⟨hbL, _, _, _⟩, hub⟩) | (⟨hC, hub⟩ | ⟨⟨⟨hbL, _⟩, _⟩, hub⟩))
      · exact ⟨hbL, hub⟩
      · exact ⟨hbL, hub⟩
      · exact ⟨(mem_filter.mp (hCL hC)).1, hub⟩
      · exact ⟨hbL, hub⟩
  -- Identity 1: sum over Bu of |(b ∩ Q).erase u| = 5
  have hid1 : B2Q.card + BExt.card + (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card +
      (Ext.filter fun b => u ∈ b ∧ b.card = 4).card = 5 := by
    have hpw : (Bu : Set Block13).PairwiseDisjoint (fun b => (b ∩ Q).erase u) := fun a ha b hb hne =>
      disjoint_left.mpr fun x hxa hxb => by
        have hsub : ({u, x} : Block13) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hxa).2).1, (mem_inter.mp (mem_erase.mp hxb).2).1⟩))
        have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
        rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hcovQ : Bu.biUnion (fun b => (b ∩ Q).erase u) = Q.erase u := by
      ext x; simp only [mem_biUnion, Bu, mem_filter, mem_erase, mem_inter]
      constructor
      · rintro ⟨_, _, hne, _, hxQ⟩; exact ⟨hne, hxQ⟩
      · rintro ⟨hne, hxQ⟩
        obtain ⟨e, heL, hue, hxe⟩ := hcov u x hne.symm
        exact ⟨e, ⟨heL, hue⟩, hne, hxe, hxQ⟩
    have h5 : ∑ b ∈ Bu, ((b ∩ Q).erase u).card = 5 := by
      have hc := congrArg Finset.card hcovQ
      rw [card_biUnion hpw, card_erase_of_mem huQ, hQ6] at hc; exact hc
    rw [hBu_eq, sum_union hdj_2_3, sum_union hdj_2Q_2F, sum_union hdj_C_Ext] at h5
    have hs1 : ∑ b ∈ B2Q, ((b ∩ Q).erase u).card = B2Q.card := by
      calc _ = ∑ _b ∈ B2Q, 1 := sum_congr rfl fun b hb => by
            rw [inter_eq_left.mpr (mem_filter.mp (mem_filter.mp hb).1).2.2,
              card_erase_of_mem (mem_filter.mp hb).2, (mem_filter.mp (mem_filter.mp hb).1).2.1]
        _ = B2Q.card := by simp
    have hs2 : ∑ b ∈ B2F, ((b ∩ Q).erase u).card = 0 := sum_eq_zero fun b hb => by
      have hb2 := (mem_filter.mp (mem_filter.mp hb).1).2.1
      have hnotQ := (mem_filter.mp (mem_filter.mp hb).1).2.2.1
      have hub := (mem_filter.mp hb).2
      have hFpos : 1 ≤ (b ∩ F).card := Nat.pos_of_ne_zero (mt (hsubQ_iff b).mpr hnotQ)
      have hp := hpart_b b
      rw [card_erase_of_mem (mem_inter.mpr ⟨hub, huQ⟩)]
      change (b ∩ Q).card - 1 = 0; omega
    have hs3 : ∑ b ∈ BC, ((b ∩ Q).erase u).card = 0 := sum_eq_zero fun b hb => by
      have hbC := (mem_filter.mp hb).1; have hub := (mem_filter.mp hb).2
      have hle4 := hb4 b (mem_filter.mp (hCL hbC)).1
      have h3 : (b ∩ F).card = 3 := hBF3 b hbC; have hp := hpart_b b
      rw [card_erase_of_mem (mem_inter.mpr ⟨hub, huQ⟩)]
      change (b ∩ Q).card - 1 = 0; omega
    have hs4 : ∑ b ∈ BExt, ((b ∩ Q).erase u).card =
        BExt.card + (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card +
        (Ext.filter fun b => u ∈ b ∧ b.card = 4).card := by
      have hpt : ∀ b ∈ BExt, ((b ∩ Q).erase u).card =
          1 + (if b ⊆ Q then 1 else 0) + (if b.card = 4 then 1 else 0) := fun b hb => by
        have hbE := (mem_filter.mp hb).1; have hub := (mem_filter.mp hb).2
        have hbL3 := (mem_sdiff.mp hbE).1; have hbNotC := (mem_sdiff.mp hbE).2
        have hbL := (mem_filter.mp hbL3).1; have hge3 := (mem_filter.mp hbL3).2
        have hle4 := hb4 b hbL; have hF1 : (b ∩ F).card ≤ 1 := hDF1 b hbL3 hbNotC; have hp := hpart_b b
        rw [card_erase_of_mem (mem_inter.mpr ⟨hub, huQ⟩)]
        change (b ∩ Q).card - 1 = 1 + (if b ⊆ Q then 1 else 0) + (if b.card = 4 then 1 else 0)
        by_cases hsq : b ⊆ Q
        · have h0 := (hsubQ_iff b).mp hsq
          by_cases hc4 : b.card = 4 <;> simp [hsq, hc4] <;> omega
        · have hne0 : (b ∩ F).card ≠ 0 := mt (hsubQ_iff b).mpr hsq
          by_cases hc4 : b.card = 4 <;> simp [hsq, hc4] <;> omega
      rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      have hA : ∑ b ∈ BExt, (if b ⊆ Q then 1 else 0) = (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card := by
        rw [← card_filter]; congr 1; ext b; simp only [BExt, mem_filter]; tauto
      have hB : ∑ b ∈ BExt, (if b.card = 4 then 1 else 0) = (Ext.filter fun b => u ∈ b ∧ b.card = 4).card := by
        rw [← card_filter]; congr 1; ext b; simp only [BExt, mem_filter]; tauto
      rw [hA, hB]
    rw [hs1, hs2, hs3, hs4] at h5; omega
  -- Identity 2: sum over Bu of |(b ∩ F)| = 7
  have hid2 : B2F.card + (Ext.filter fun b => u ∈ b ∧ ¬ b ⊆ Q).card + 3 * BC.card = 7 := by
    have hpw : (Bu : Set Block13).PairwiseDisjoint (fun b => b ∩ F) := fun a ha b hb hne =>
      disjoint_left.mpr fun x hxa hxb => by
        have hxu : x ≠ u := fun h => huNotF (h ▸ (mem_inter.mp hxa).2)
        have hsub : ({u, x} : Block13) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hxa).1, (mem_inter.mp hxb).1⟩))
        have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
        rw [card_pair hxu.symm] at hle; omega
    have hcovF : Bu.biUnion (fun b => b ∩ F) = F := by
      ext x; simp only [mem_biUnion, Bu, mem_filter, mem_inter]
      constructor
      · rintro ⟨_, _, _, hxF⟩; exact hxF
      · intro hxF
        have hux : u ≠ x := fun h => huNotF (h ▸ hxF)
        obtain ⟨e, heL, hue, hxe⟩ := hcov u x hux
        exact ⟨e, ⟨heL, hue⟩, hxe, hxF⟩
    have h7 : ∑ b ∈ Bu, (b ∩ F).card = 7 := by
      have hc := congrArg Finset.card hcovF
      rw [card_biUnion hpw, hF7] at hc; exact hc
    rw [hBu_eq, sum_union hdj_2_3, sum_union hdj_2Q_2F, sum_union hdj_C_Ext] at h7
    have hs1 : ∑ b ∈ B2Q, (b ∩ F).card = 0 := sum_eq_zero fun b hb =>
      (hsubQ_iff b).mp (mem_filter.mp (mem_filter.mp hb).1).2.2
    have hs2 : ∑ b ∈ B2F, (b ∩ F).card = B2F.card := by
      calc _ = ∑ _b ∈ B2F, 1 := sum_congr rfl fun b hb => by
            have hb2 := (mem_filter.mp (mem_filter.mp hb).1).2.1
            have hnotQ := (mem_filter.mp (mem_filter.mp hb).1).2.2.1
            have hub := (mem_filter.mp hb).2
            have hFpos : 1 ≤ (b ∩ F).card := Nat.pos_of_ne_zero (mt (hsubQ_iff b).mpr hnotQ)
            have hQpos : 1 ≤ (b ∩ Q).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨hub, huQ⟩⟩
            have hp := hpart_b b; omega
        _ = B2F.card := by simp
    have hs3 : ∑ b ∈ BC, (b ∩ F).card = 3 * BC.card := by
      calc _ = ∑ _b ∈ BC, 3 := sum_congr rfl fun b hb => hBF3 b (mem_filter.mp hb).1
        _ = 3 * BC.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hs4 : ∑ b ∈ BExt, (b ∩ F).card = (Ext.filter fun b => u ∈ b ∧ ¬ b ⊆ Q).card := by
      have hpt : ∀ b ∈ BExt, (b ∩ F).card = if ¬ b ⊆ Q then 1 else 0 := fun b hb => by
        have hbE := (mem_filter.mp hb).1
        have hF1 : (b ∩ F).card ≤ 1 := hDF1 b (mem_sdiff.mp hbE).1 (mem_sdiff.mp hbE).2
        by_cases hsq : b ⊆ Q
        · rw [if_neg (not_not.mpr hsq)]; exact (hsubQ_iff b).mp hsq
        · rw [if_pos hsq]; have hne0 : (b ∩ F).card ≠ 0 := mt (hsubQ_iff b).mpr hsq; omega
      rw [sum_congr rfl hpt, ← card_filter]; congr 1; ext b; simp only [BExt, mem_filter]; tauto
    rw [hs1, hs2, hs3, hs4] at h7; omega
  exact ⟨hid1, hid2⟩

/-- Helper: edge-neighborhood degree in `R ⊆ EQQ` splits cleanly into endpoint degrees. -/
lemma edge_nbr_card_split (EQQ : Finset Block13) (hEQQ2 : ∀ e ∈ EQQ, e.card = 2)
    (R : Finset Block13) (hR : R ⊆ EQQ)
    (e : Block13) (_he : e ∈ R) (u v : Fin 13) (heuv : e = {u, v}) (huv : u ≠ v) :
    ((R.erase e).filter fun e' => (e ∩ e').Nonempty).card =
      ((R.erase e).filter fun e' => u ∈ e').card + ((R.erase e).filter fun e' => v ∈ e').card := by
  have hdj : Disjoint ((R.erase e).filter fun e' => u ∈ e') ((R.erase e).filter fun e' => v ∈ e') :=
    disjoint_filter.mpr fun e' he' hu' hv' => by
      have hne := (mem_erase.mp he').1
      have he'2 := hEQQ2 e' (hR (mem_of_mem_erase he'))
      have heq : e' = {u, v} := (eq_of_subset_of_card_le
        (insert_subset hu' (singleton_subset_iff.mpr hv')) (by rw [card_pair huv, he'2])).symm
      exact hne (heq.trans heuv.symm)
  rw [← card_union_of_disjoint hdj]
  congr 1; ext e'; simp only [mem_filter, mem_union, heuv]
  constructor
  · rintro ⟨he', w, hw⟩
    have hw1 : w = u ∨ w = v := by simpa using (mem_inter.mp hw).1
    rcases hw1 with rfl | rfl
    · exact Or.inl ⟨he', (mem_inter.mp hw).2⟩
    · exact Or.inr ⟨he', (mem_inter.mp hw).2⟩
  · rintro (⟨he', hu'⟩ | ⟨he', hv'⟩)
    · exact ⟨he', u, mem_inter.mpr ⟨mem_insert_self _ _, hu'⟩⟩
    · exact ⟨he', v, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hv'⟩⟩

set_option maxHeartbeats 2400000 in
/-- Universal Stage 1.5 recoloring lemma for `k = 8` (`k_4 = 1` and `k_4 = 2`):
given any proper `List8`-coloring `col0` of `EQQ` and a set `F_need ⊆ F` of Fano points
whose 3 `C`-blocks lie inside `F` (so `S c ∩ Q` only gets `Ext` blocks of size `≥ 2` on `Q`),
if `F_need.card * (target / 2) ≤ EQQ.card` and `target ∈ {2, 4}`, then we can recolor `EQQ`
to a proper `List8`-coloring `col` where every `v ∈ F_need` has at least `target` blocked
`Q`-incidences inside its 3 Fano colors `F_cols v`. -/
lemma fano_recolor_eqq_for_Fneed (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3_prop : ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (F_need : Block13)
    (hFn_sub : F_need ⊆ Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)
    (hFn_C_subF : ∀ v ∈ F_need, ∀ B ∈ C, v ∈ B → B ⊆ Finset.univ.filter fun w : Fin 13 => (C.filter fun b => w ∈ b).card = 3)
    (target : ℕ) (htarget : target = 2 ∨ target = 4)
    (hEQQ_ge : F_need.card * (target / 2) ≤
      (L.filter fun e => e.card = 2 ∧ e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card)
    (col0 : Block13 → Fin 8)
    (hcol0_d : ∀ e ∈ L.filter fun e => e.card = 2 ∧ e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
      Disjoint e ((L.filter fun b => 3 ≤ b.card).filter (fun b => ∃ hb : b ∈ L.filter fun b => 3 ≤ b.card, Fin.castSucc (c3 ⟨b, hb⟩) = col0 e) |>.biUnion id))
    (hcol0_p : ∀ e₁ ∈ L.filter fun e => e.card = 2 ∧ e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
      ∀ e₂ ∈ L.filter fun e => e.card = 2 ∧ e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
      e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col0 e₁ ≠ col0 e₂) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    let Q := Finset.univ \ F
    let L3 := L.filter fun b => 3 ≤ b.card
    let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
    let c8 : ↑L3 → Fin 8 := fun A => Fin.castSucc (c3 A)
    let S (c : Fin 8) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c8 ⟨b, hb⟩ = c).biUnion id
    let Fcols (v : Fin 13) : Finset (Fin 8) := (C.filter fun B => v ∈ B).attach.image fun B => c8 ⟨B.1, hCL (mem_filter.mp B.2).1⟩
    let Qcov (col : Block13 → Fin 8) (c : Fin 8) : Block13 := Q.filter fun u => u ∈ S c ∨ ∃ e ∈ EQQ, col e = c ∧ u ∈ e
    ∃ col : Block13 → Fin 8,
      (∀ e ∈ EQQ, Disjoint e (S (col e))) ∧
      (∀ e₁ ∈ EQQ, ∀ e₂ ∈ EQQ, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) ∧
      (∀ v ∈ F_need, target ≤ ∑ c ∈ Fcols v, (Qcov col c).card) := by
  intro F Q L3 EQQ c8 S Fcols Qcov
  let Valid (col : Block13 → Fin 8) : Prop :=
    (∀ e ∈ EQQ, Disjoint e (S (col e))) ∧
    (∀ e₁ ∈ EQQ, ∀ e₂ ∈ EQQ, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂)
  let Iin (col : Block13 → Fin 8) (v : Fin 13) : ℕ := ∑ c ∈ Fcols v, (Qcov col c).card
  let Phi (col : Block13 → Fin 8) : ℕ := ∑ v ∈ F_need, min (Iin col v) target
  -- Helper 1: |Fcols v| = 3 for all v ∈ F_need!
  have hFcols3 : ∀ v ∈ F_need, (Fcols v).card = 3 := fun v hv => by
    have hvF := hFn_sub hv
    have hinj : Set.InjOn (fun B : ↑(C.filter fun B => v ∈ B) => c8 ⟨B.1, hCL (mem_filter.mp B.2).1⟩)
        ((C.filter fun B => v ∈ B).attach : Set _) := fun A _ B _ heq => by
      by_contra hne
      have hAB : (⟨A.1, hCL (mem_filter.mp A.2).1⟩ : ↑L3) ≠ ⟨B.1, hCL (mem_filter.mp B.2).1⟩ := fun h =>
        hne (Subtype.ext (Subtype.mk.inj h))
      have hint : (A.1 ∩ B.1).Nonempty := ⟨v, mem_inter.mpr ⟨(mem_filter.mp A.2).2, (mem_filter.mp B.2).2⟩⟩
      exact hc3_prop _ _ hAB hint (Fin.castSucc_injective 7 heq)
    dsimp only [Fcols]
    rw [card_image_of_injOn hinj, card_attach, (mem_filter.mp hvF).2]
  -- Helper 2: For any valid col, |Qcov col c| = |S c ∩ Q| + 2 * |(EQQ.filter (col = c))|!
  have hQcov_eq : ∀ col, Valid col → ∀ c : Fin 8,
      (Qcov col c).card = (S c ∩ Q).card + 2 * (EQQ.filter fun e => col e = c).card := fun col hval c => by
    let Ec := EQQ.filter fun e => col e = c
    have hdj : Disjoint (S c ∩ Q) (Ec.biUnion id) := disjoint_left.mpr fun u hu1 hu2 => by
      obtain ⟨e, heEc, hue⟩ := mem_biUnion.mp hu2
      have heE := (mem_filter.mp heEc).1; have hec := (mem_filter.mp heEc).2
      exact disjoint_left.mp (hec ▸ hval.1 e heE) hue (mem_inter.mp hu1).1
    have hun : Qcov col c = (S c ∩ Q) ∪ Ec.biUnion id := by
      ext u; simp only [Qcov, Ec, mem_union, mem_inter, mem_filter, mem_biUnion, id_eq]
      constructor
      · rintro ⟨huQ, huS | ⟨e, heE, hec, hue⟩⟩
        · exact Or.inl ⟨huS, huQ⟩
        · exact Or.inr ⟨e, ⟨heE, hec⟩, hue⟩
      · rintro (⟨huS, huQ⟩ | ⟨e, ⟨heE, hec⟩, hue⟩)
        · exact ⟨huQ, Or.inl huS⟩
        · exact ⟨(mem_filter.mp heE).2.2 hue, Or.inr ⟨e, heE, hec, hue⟩⟩
    have hpw : (Ec : Set Block13).PairwiseDisjoint id := fun e1 h1 e2 h2 hne => by
      by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hx1, hx2⟩ := hnd
      exact hval.2 e1 (mem_filter.mp h1).1 e2 (mem_filter.mp h2).1 hne ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
        ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    rw [hun, card_union_of_disjoint hdj, card_biUnion hpw]
    have h2 : ∑ e ∈ Ec, (id e).card = 2 * Ec.card := by
      calc ∑ e ∈ Ec, e.card = ∑ _e ∈ Ec, 2 := sum_congr rfl fun e he => (mem_filter.mp (mem_filter.mp he).1).2.1
        _ = 2 * Ec.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [h2]
  -- Helper 3: For v ∈ F_need and c ∈ Fcols v, |S c ∩ Q| = 0 ∨ 2 ≤ |S c ∩ Q|!
  have hScQ_0_or_ge2 : ∀ v ∈ F_need, ∀ c ∈ Fcols v, (S c ∩ Q).card = 0 ∨ 2 ≤ (S c ∩ Q).card := fun v hv c hc => by
    by_cases h0 : (S c ∩ Q).card = 0
    · exact Or.inl h0
    · right
      obtain ⟨u, hu⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      have huS := (mem_inter.mp hu).1; have huQ := (mem_inter.mp hu).2
      obtain ⟨D, hDF, huD⟩ := mem_biUnion.mp huS
      obtain ⟨hDL3, hDL3', hcD⟩ := mem_filter.mp hDF
      -- D ∉ C (since if D ∈ C, then c8 D = c ∈ Fcols v -> D is the unique C-block of color c, which hits v so D ⊆ F!)
      have hDnC : D ∉ C := fun hDC => by
        obtain ⟨B, _, hcB⟩ := mem_image.mp hc
        have hBC := (mem_filter.mp B.2).1; have hvB := (mem_filter.mp B.2).2
        have hDB : D = B.1 := by
          by_contra hne
          have hpair := (fano_pair_covered_by_C L hlin C hCL hF7 hBF3)
          -- D and B.1 are distinct blocks in C, wait: c3 D = c3 B.1 -> they must be disjoint!
          -- Wait: two distinct blocks in C intersect in F (Fano!), so c3 is injective on C!
          have hDF3 : (D ∩ F).card = 3 := hBF3 D hDC
          have hBF3' : (B.1 ∩ F).card = 3 := hBF3 B.1 hBC
          have hDB_int : (D ∩ B.1).Nonempty := by
            by_contra hno; rw [not_nonempty_iff_eq_empty] at hno
            have hdj : Disjoint (D ∩ F) (B.1 ∩ F) := disjoint_left.mpr fun x h1 h2 =>
              notMem_empty x (hno ▸ mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩)
            obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (D ∩ F).card)
            have hxD := (mem_inter.mp hx).1; have hxF := (mem_inter.mp hx).2
            let Cx := (C.filter fun X => x ∈ X).erase D
            have hCx2 : Cx.card = 2 := by rw [card_erase_of_mem (mem_filter.mpr ⟨hDC, hxD⟩), (mem_filter.mp hxF).2]
            have hsum3 : 3 ≤ ∑ X ∈ Cx, (X ∩ (B.1 ∩ F)).card := by
              have hsub : B.1 ∩ F ⊆ Cx.biUnion fun X => X ∩ (B.1 ∩ F) := fun y hy => by
                have hyF := (mem_inter.mp hy).2
                have hyx : y ≠ x := fun h => disjoint_left.mp hdj hx (h ▸ hy)
                obtain ⟨X, hXC, hxX, hyX⟩ := hpair.1 x hxF y hyF hyx.symm
                have hXD : X ≠ D := fun h => disjoint_left.mp hdj (mem_inter.mpr ⟨h ▸ hyX, hyF⟩) hy
                exact mem_biUnion.mpr ⟨X, mem_erase.mpr ⟨hXD, mem_filter.mpr ⟨hXC, hxX⟩⟩, mem_inter.mpr ⟨hyX, hy⟩⟩
              exact (by omega : 3 ≤ (B.1 ∩ F).card).trans ((card_le_card hsub).trans card_biUnion_le)
            have hex2 : ∃ X ∈ Cx, 2 ≤ (X ∩ (B.1 ∩ F)).card := by
              by_contra hall; push Not at hall
              have hle2 : ∑ X ∈ Cx, (X ∩ (B.1 ∩ F)).card ≤ 2 :=
                (sum_le_sum fun X hX => (by have := hall X hX; omega : (X ∩ (B.1 ∩ F)).card ≤ 1)).trans
                  (by rw [sum_const, hCx2, smul_eq_mul])
              omega
            obtain ⟨X, hXCx, hX2⟩ := hex2
            have hXC := (mem_filter.mp (mem_of_mem_erase hXCx)).1
            have hxX := (mem_filter.mp (mem_of_mem_erase hXCx)).2
            have hXB : X = B.1 := by
              by_contra hne'
              have hle1 := (card_le_card (show X ∩ (B.1 ∩ F) ⊆ X ∩ B.1 from fun z hz =>
                mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (mem_inter.mp hz).2).1⟩)).trans
                (hlin X (mem_filter.mp (hCL hXC)).1 B.1 (mem_filter.mp (hCL hBC)).1 hne')
              omega
            exact disjoint_left.mp hdj hx (mem_inter.mpr ⟨hXB ▸ hxX, hxF⟩)
          exact hc3_prop ⟨D, hDL3'⟩ ⟨B.1, hCL hBC⟩ (fun h => hne (Subtype.mk.inj h)) hDB_int
            (Fin.castSucc_injective 7 (hcD.trans hcB.symm))
        exact (mem_sdiff.mp huQ).2 (hFn_C_subF v hv B.1 hBC hvB (hDB ▸ huD))
      -- D ∈ L3 \ C -> |D ∩ F| ≤ 1 and |D| ≥ 3 -> |D ∩ Q| ≥ 2, and D ∩ Q ⊆ S c ∩ Q!
      have hDQ_ge2 : 2 ≤ (D ∩ Q).card := by
        have hdj : Disjoint (D ∩ Q) (D ∩ F) := disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        have hun : (D ∩ Q) ∪ (D ∩ F) = D := by
          ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          by_cases hx : x ∈ F <;> simp [hx]
        have hpart : (D ∩ Q).card + (D ∩ F).card = D.card := by rw [← card_union_of_disjoint hdj, hun]
        have hD3 := (mem_filter.mp hDL3).2
        have hDF1' : (D ∩ F).card ≤ 1 := hDF1 D hDL3 hDnC
        omega
      have hsub : D ∩ Q ⊆ S c ∩ Q := fun x hx =>
        mem_inter.mpr ⟨mem_biUnion.mpr ⟨D, hDF, (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩
      exact hDQ_ge2.trans (card_le_card hsub)
  -- Take a valid col maximizing Phi(col) via Finset / Nat bound (Phi ≤ F_need.card * target)!
  have hPhi_le : ∀ col, Phi col ≤ F_need.card * target := fun col =>
    (sum_le_sum fun _ _ => Nat.min_le_right _ _).trans (by rw [sum_const, smul_eq_mul])
  -- Find maximum k ≤ F_need.card * target achieved by some valid col!
  let achievable := (range (F_need.card * target + 1)).filter fun k => ∃ col, Valid col ∧ Phi col = k
  have hach_ne : achievable.Nonempty := ⟨Phi col0, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hPhi_le col0)), col0, ⟨hcol0_d, hcol0_p⟩, rfl⟩⟩
  let kmax := achievable.max' hach_ne
  have hkmax_mem : kmax ∈ achievable := max'_mem achievable hach_ne
  obtain ⟨col, hcol_val, hcol_phi⟩ := (mem_filter.mp hkmax_mem).2
  refine ⟨col, hcol_val.1, hcol_val.2, fun v0 hv0 => ?_⟩
  by_contra hlt; push Not at hlt
  have hlt_I : Iin col v0 < target := hlt
  -- Find an empty color c_empty ∈ Fcols v0 with Qcov col c_empty = ∅!
  have hex_empty : ∃ c ∈ Fcols v0, (Qcov col c).card = 0 := by
    by_contra hall; push Not at hall
    have hge2 : ∀ c ∈ Fcols v0, 2 ≤ (Qcov col c).card := fun c hc => by
      have hne0 := hall c hc
      rw [hQcov_eq col hcol_val c] at hne0 ⊢
      rcases hScQ_0_or_ge2 v0 hv0 c hc with h0 | h2
      · omega
      · omega
    have hsum6 : 6 ≤ Iin col v0 :=
      (by rw [hFcols3 v0 hv0] : 6 ≤ (Fcols v0).card * 2).trans
        (by rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum hge2)
    dsimp only [Iin] at hsum6; omega
  obtain ⟨c_empty, hc_emp_F, hc_emp_0⟩ := hex_empty
  have hc_emp_Sc : S c_empty ∩ Q = ∅ := by
    have h1 := hQcov_eq col hcol_val c_empty; rw [hc_emp_0] at h1
    exact card_eq_zero.mp (by omega)
  have hc_emp_EQQ : ∀ e ∈ EQQ, col e ≠ c_empty := fun e he heq => by
    have h1 := hQcov_eq col hcol_val c_empty; rw [hc_emp_0] at h1
    have hpos : 1 ≤ (EQQ.filter fun e' => col e' = c_empty).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, heq⟩⟩
    omega
  -- Protected edges: Prot w = if Iin col w ≤ target + 1 then EQQ.filter (col · ∈ Fcols w) else ∅
  let Prot (w : Fin 13) : Finset Block13 :=
    if Iin col w ≤ target + 1 then EQQ.filter fun e => col e ∈ Fcols w else ∅
  have hProt_le : ∀ w ∈ F_need, (Prot w).card ≤ target / 2 := fun w _ => by
    dsimp only [Prot]
    split_ifs with hle
    · have hsum_le : 2 * (EQQ.filter fun e => col e ∈ Fcols w).card ≤ Iin col w := by
        have hpart : (EQQ.filter fun e => col e ∈ Fcols w).card =
            ∑ c ∈ Fcols w, (EQQ.filter fun e => col e = c).card := by
          rw [← card_biUnion (fun c1 _ c2 _ hne => disjoint_left.mpr fun e h1 h2 =>
            hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
          congr 1; ext e; simp only [mem_filter, mem_biUnion]
          exact ⟨fun ⟨he, hF⟩ => ⟨col e, hF, he, rfl⟩, fun ⟨c, hc, he, hce⟩ => ⟨he, hce ▸ hc⟩⟩
        rw [hpart, mul_sum]
        exact sum_le_sum fun c _ => by rw [hQcov_eq col hcol_val c]; omega
      omega
    · rw [card_empty]; omega
  have hProt_v0_lt : (Prot v0).card < target / 2 := by
    dsimp only [Prot]; rw [if_pos (by omega)]
    have hsum_le : 2 * (EQQ.filter fun e => col e ∈ Fcols v0).card ≤ Iin col v0 := by
      have hpart : (EQQ.filter fun e => col e ∈ Fcols v0).card =
          ∑ c ∈ Fcols v0, (EQQ.filter fun e => col e = c).card := by
        rw [← card_biUnion (fun c1 _ c2 _ hne => disjoint_left.mpr fun e h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
        congr 1; ext e; simp only [mem_filter, mem_biUnion]
        exact ⟨fun ⟨he, hF⟩ => ⟨col e, hF, he, rfl⟩, fun ⟨c, hc, he, hce⟩ => ⟨he, hce ▸ hc⟩⟩
      rw [hpart, mul_sum]
      exact sum_le_sum fun c _ => by rw [hQcov_eq col hcol_val c]; omega
    omega
  have hbiU_lt : (F_need.biUnion Prot).card < EQQ.card := by
    have hsum_lt : ∑ w ∈ F_need, (Prot w).card < F_need.card * (target / 2) := by
      rw [← add_sum_erase F_need _ hv0]
      have hrest : ∑ w ∈ F_need.erase v0, (Prot w).card ≤ (F_need.card - 1) * (target / 2) :=
        (sum_le_sum fun w hw => hProt_le w (mem_of_mem_erase hw)).trans
          (by rw [sum_const, card_erase_of_mem hv0, smul_eq_mul])
      have hpos : 1 ≤ F_need.card := card_pos.mpr ⟨v0, hv0⟩
      rcases htarget with rfl | rfl <;> omega
    exact card_biUnion_le.trans_lt (hsum_lt.trans_le hEQQ_ge)
  -- Pick an unprotected edge e0 ∈ EQQ \ F_need.biUnion Prot!
  have hex_e0 : ∃ e0 ∈ EQQ, e0 ∉ F_need.biUnion Prot := by
    by_contra hall; push Not at hall
    have := card_le_card (show EQQ ⊆ F_need.biUnion Prot from hall); omega
  obtain ⟨e0, he0E, he0NotP⟩ := hex_e0
  have he0_not_v0 : col e0 ∉ Fcols v0 := fun hmem =>
    he0NotP (mem_biUnion.mpr ⟨v0, hv0, by dsimp only [Prot]; rw [if_pos (by omega)]; exact mem_filter.mpr ⟨he0E, hmem⟩⟩)
  -- Define col' by recoloring e0 -> c_empty!
  let col' : Block13 → Fin 8 := fun e => if e = e0 then c_empty else col e
  have hcol'_val : Valid col' := by
    refine ⟨fun e he => ?_, fun e1 h1 e2 h2 hne hint => ?_⟩
    · dsimp only [col']
      by_cases heq : e = e0
      · rw [if_pos heq]
        refine disjoint_left.mpr fun x hxe hxS =>
          notMem_empty x (hc_emp_Sc ▸ mem_inter.mpr ⟨hxS, (mem_filter.mp he).2.2 hxe⟩)
      · rw [if_neg heq]; exact hcol_val.1 e he
    · dsimp only [col']
      by_cases h10 : e1 = e0
      · have h20 : e2 ≠ e0 := fun h => hne (h10.trans h.symm)
        rw [if_pos h10, if_neg h20]; exact (hc_emp_EQQ e2 h2).symm
      · by_cases h20 : e2 = e0
        · rw [if_neg h10, if_pos h20]; exact hc_emp_EQQ e1 h1
        · rw [if_neg h10, if_neg h20]; exact hcol_val.2 e1 h1 e2 h2 hne hint
  -- Compare Qcov col' c vs Qcov col c for every c : Fin 8!
  have hQcov_emp : (Qcov col' c_empty).card = 2 := by
    rw [hQcov_eq col' hcol'_val c_empty, card_eq_zero.mpr hc_emp_Sc, zero_add]
    have hfilt : (EQQ.filter fun e => col' e = c_empty) = {e0} := by
      ext e; simp only [col', mem_filter, mem_singleton]
      constructor
      · rintro ⟨he, hce⟩
        by_cases heq : e = e0
        · exact heq
        · rw [if_neg heq] at hce; exact absurd hce (hc_emp_EQQ e he)
      · rintro rfl; exact ⟨he0E, if_pos rfl⟩
    rw [hfilt, card_singleton]
  have hQcov_other : ∀ c : Fin 8, c ≠ c_empty →
      (Qcov col' c).card = (Qcov col c).card - (if col e0 = c then 2 else 0) := fun c hne => by
    rw [hQcov_eq col' hcol'_val c, hQcov_eq col hcol_val c]
    have hfilt : (EQQ.filter fun e => col' e = c) = (EQQ.filter fun e => col e = c).erase e0 := by
      ext e; simp only [col', mem_filter, mem_erase]
      constructor
      · rintro ⟨he, hce⟩
        by_cases heq : e = e0
        · rw [if_pos heq] at hce; exact absurd hce.symm hne
        · rw [if_neg heq] at hce; exact ⟨heq, he, hce⟩
      · rintro ⟨heq, he, hce⟩; rw [if_neg heq]; exact ⟨he, hce⟩
    rw [hfilt]
    by_cases hc0 : col e0 = c
    · rw [if_pos hc0, card_erase_of_mem (mem_filter.mpr ⟨he0E, hc0⟩)]
      have hpos : 1 ≤ (EQQ.filter fun e => col e = c).card := card_pos.mpr ⟨e0, mem_filter.mpr ⟨he0E, hc0⟩⟩
      omega
    · have hnotm : e0 ∉ EQQ.filter fun e => col e = c := fun h => hc0 (mem_filter.mp h).2
      rw [if_neg hc0, erase_eq_of_notMem hnotm]; omega
  -- Hence Iin col' v0 = Iin col v0 + 2, and min (Iin col' w) target ≥ min (Iin col w) target for all w ∈ F_need!
  have hIin_v0 : Iin col' v0 = Iin col v0 + 2 := by
    dsimp only [Iin]
    rw [← add_sum_erase (Fcols v0) _ hc_emp_F, ← add_sum_erase (Fcols v0) (fun c => (Qcov col c).card) hc_emp_F]
    have hrest : ∑ c ∈ (Fcols v0).erase c_empty, (Qcov col' c).card =
        ∑ c ∈ (Fcols v0).erase c_empty, (Qcov col c).card := sum_congr rfl fun c hc => by
      have hne0 : col e0 ≠ c := fun h => he0_not_v0 (h.symm ▸ mem_of_mem_erase hc)
      rw [hQcov_other c (mem_erase.mp hc).1, if_neg hne0, Nat.sub_zero]
    rw [hrest, hQcov_emp, hc_emp_0]; omega
  have hmin_ge : ∀ w ∈ F_need, min (Iin col w) target ≤ min (Iin col' w) target := fun w hw => by
    by_cases hold : col e0 ∈ Fcols w
    · -- Since e0 ∉ Prot w, we MUST have Iin col w ≥ target + 2!
      have hbig : target + 2 ≤ Iin col w := by
        by_contra hle
        exact he0NotP (mem_biUnion.mpr ⟨w, hw, by dsimp only [Prot]; rw [if_pos (by omega)]; exact mem_filter.mpr ⟨he0E, hold⟩⟩)
      have hdrop : Iin col w - 2 ≤ Iin col' w := by
        dsimp only [Iin]
        have hcne : col e0 ≠ c_empty := hc_emp_EQQ e0 he0E
        rw [← add_sum_erase (Fcols w) (fun c => (Qcov col c).card) hold,
          ← add_sum_erase (Fcols w) (fun c => (Qcov col' c).card) hold]
        have h1 : (Qcov col' (col e0)).card = (Qcov col (col e0)).card - 2 := by
          have := hQcov_other (col e0) hcne; rwa [if_pos rfl] at this
        have h2 : ∑ c ∈ (Fcols w).erase (col e0), (Qcov col c).card ≤
            ∑ c ∈ (Fcols w).erase (col e0), (Qcov col' c).card := sum_le_sum fun c hc => by
          by_cases hce : c = c_empty
          · rw [hce, hQcov_emp, hc_emp_0]; omega
          · have hne_c : col e0 ≠ c := (mem_erase.mp hc).1.symm
            rw [hQcov_other c hce, if_neg hne_c, Nat.sub_zero]
        omega
      omega
    · have hle_w : Iin col w ≤ Iin col' w := sum_le_sum fun c hc => by
        by_cases hce : c = c_empty
        · rw [hce, hQcov_emp, hc_emp_0]; omega
        · have hne0 : col e0 ≠ c := fun h => hold (h.symm ▸ hc)
          rw [hQcov_other c hce, if_neg hne0, Nat.sub_zero]
      omega
  -- Therefore Phi col' > Phi col = kmax, contradicting maximality!
  have hPhi_gt : Phi col < Phi col' := by
    dsimp only [Phi]
    rw [← add_sum_erase F_need _ hv0, ← add_sum_erase F_need (fun v => min (Iin col' v) target) hv0]
    have hrest : ∑ v ∈ F_need.erase v0, min (Iin col v) target ≤ ∑ v ∈ F_need.erase v0, min (Iin col' v) target :=
      sum_le_sum fun v hv => hmin_ge v (mem_of_mem_erase hv)
    omega
  have hach' : Phi col' ∈ achievable :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hPhi_le col')), col', hcol'_val, rfl⟩
  have hle_max : Phi col' ≤ kmax := le_max' achievable (Phi col') hach'
  omega

set_option maxHeartbeats 2400000 in
/-- Gale-Shapley stable matching on a finite bipartite graph `G ⊆ Fin m × Fin k`
with strict priority orders `ordW` (at each left vertex) and `ordC` (at each right vertex). -/
lemma exists_stable_matching {m k : ℕ}
    (G : Finset (Fin m × Fin k))
    (ordW : Fin m → Fin k → ℕ)
    (ordC : Fin k → Fin m → ℕ)
    (hordW_inj : ∀ i : Fin m, ∀ c₁ c₂ : Fin k, (i, c₁) ∈ G → (i, c₂) ∈ G → c₁ ≠ c₂ → ordW i c₁ ≠ ordW i c₂)
    (hordC_inj : ∀ c : Fin k, ∀ i₁ i₂ : Fin m, (i₁, c) ∈ G → (i₂, c) ∈ G → i₁ ≠ i₂ → ordC c i₁ ≠ ordC c i₂) :
    ∃ M ⊆ G,
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ e ∈ G \ M,
        (∃ c' : Fin k, (e.1, c') ∈ M ∧ ordW e.1 c' > ordW e.1 e.2) ∨
        (∃ i' : Fin m, (i', e.2) ∈ M ∧ ordC e.2 i' > ordC e.2 e.1)) := by
  -- Induction on measure `n = Avail.card + (m - M.card)`
  suffices h : ∀ n : ℕ, ∀ Avail M : Finset (Fin m × Fin k),
      M ⊆ Avail → Avail ⊆ G →
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) →
      (∀ e ∈ G \ Avail, ∃ i' : Fin m, (i', e.2) ∈ M ∧ ordC e.2 i' > ordC e.2 e.1) →
      (∀ e ∈ M, ∀ c' : Fin k, (e.1, c') ∈ Avail → ordW e.1 c' ≤ ordW e.1 e.2) →
      Avail.card + (m - M.card) ≤ n →
      ∃ M' ⊆ G,
        (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
        (∀ e ∈ G \ M',
          (∃ c' : Fin k, (e.1, c') ∈ M' ∧ ordW e.1 c' > ordW e.1 e.2) ∨
          (∃ i' : Fin m, (i', e.2) ∈ M' ∧ ordC e.2 i' > ordC e.2 e.1)) by
    exact h (G.card + m) G ∅ (empty_subset _) Subset.rfl
      (fun _ h => absurd h (notMem_empty _))
      (fun e he => absurd (mem_sdiff.mp he).1 (mem_sdiff.mp he).2)
      (fun _ h => absurd h (notMem_empty _))
      (by simp)
  intro n
  induction n with
  | zero =>
    intro Avail M hMA hAG hMm hrej hbest hmeas
    have hA0 : Avail.card = 0 := by omega
    have hAe : Avail = ∅ := card_eq_zero.mp hA0
    refine ⟨M, hMA.trans hAG, hMm, fun e he => Or.inr (hrej e (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1, by rw [hAe]; exact notMem_empty _⟩))⟩
  | succ n ih =>
    intro Avail M hMA hAG hMm hrej hbest hmeas
    have hM_le_m : M.card ≤ m := by
      have hinj : Set.InjOn Prod.fst (M : Set (Fin m × Fin k)) := fun a ha b hb heq => by
        by_contra hne; exact (hMm a (mem_coe.mp ha) b (mem_coe.mp hb) hne).1 heq
      calc M.card = (M.image Prod.fst).card := (card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin m)).card := card_le_card (subset_univ _)
        _ = m := by rw [card_univ, Fintype.card_fin]
    by_cases hex : ∃ i : Fin m, (∃ c : Fin k, (i, c) ∈ Avail) ∧ ¬ ∃ c : Fin k, (i, c) ∈ M
    · obtain ⟨i0, ⟨c_any, hc_any⟩, hi0_unm⟩ := hex
      let Cand : Finset (Fin k) := Finset.univ.filter fun c => (i0, c) ∈ Avail
      have hCand_ne : Cand.Nonempty := ⟨c_any, mem_filter.mpr ⟨mem_univ _, hc_any⟩⟩
      obtain ⟨c0, hc0_mem, hc0_max⟩ := Finset.exists_max_image Cand (ordW i0) hCand_ne
      have hi0c0_A : (i0, c0) ∈ Avail := (mem_filter.mp hc0_mem).2
      have hi0c0_G : (i0, c0) ∈ G := hAG hi0c0_A
      have hi0c0_nM : (i0, c0) ∉ M := fun hm => hi0_unm ⟨c0, hm⟩
      by_cases hc0_m : ∃ i1 : Fin m, (i1, c0) ∈ M
      · obtain ⟨i1, hi1c0_M⟩ := hc0_m
        have hi01_ne : i0 ≠ i1 := fun h => hi0_unm ⟨c0, h ▸ hi1c0_M⟩
        have hord_ne : ordC c0 i0 ≠ ordC c0 i1 :=
          hordC_inj c0 i0 i1 hi0c0_G (hAG (hMA hi1c0_M)) hi01_ne
        by_cases hgt : ordC c0 i0 > ordC c0 i1
        · -- c0 switches from i1 to i0; reject (i1, c0)!
          let Avail' := Avail.erase (i1, c0)
          let M' := insert (i0, c0) (M.erase (i1, c0))
          have hA'card : Avail'.card = Avail.card - 1 := card_erase_of_mem (hMA hi1c0_M)
          have hM'card : M'.card = M.card := by
            rw [card_insert_of_notMem (fun h => hi0c0_nM (mem_of_mem_erase h)), card_erase_of_mem hi1c0_M]
            have : 1 ≤ M.card := card_pos.mpr ⟨(i1, c0), hi1c0_M⟩; omega
          have hposA : 1 ≤ Avail.card := card_pos.mpr ⟨(i1, c0), hMA hi1c0_M⟩
          refine ih Avail' M' ?_ ((erase_subset _ _).trans hAG) ?_ ?_ ?_ (by omega)
          · intro e he; rcases mem_insert.mp he with rfl | he'
            · exact mem_erase.mpr ⟨fun h => hi01_ne (congrArg Prod.fst h), hi0c0_A⟩
            · exact mem_erase.mpr ⟨(mem_erase.mp he').1, hMA (mem_of_mem_erase he')⟩
          · intro e1 h1 e2 h2 hne
            rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
            · exact absurd rfl hne
            · refine ⟨fun h => by
                  dsimp only at h
                  have heq : (i0, e2.2) = e2 := Prod.ext h rfl
                  exact hi0_unm ⟨e2.2, by rw [heq]; exact mem_of_mem_erase h2'⟩,
                fun h => ?_⟩
              have he2M := mem_of_mem_erase h2'
              have hne' : e2 ≠ (i1, c0) := (mem_erase.mp h2').1
              exact (hMm e2 he2M (i1, c0) hi1c0_M hne').2 h.symm
            · refine ⟨fun h => by
                  dsimp only at h
                  have heq : (i0, e1.2) = e1 := Prod.ext h.symm rfl
                  exact hi0_unm ⟨e1.2, by rw [heq]; exact mem_of_mem_erase h1'⟩,
                fun h => ?_⟩
              have he1M := mem_of_mem_erase h1'
              have hne' : e1 ≠ (i1, c0) := (mem_erase.mp h1').1
              exact (hMm e1 he1M (i1, c0) hi1c0_M hne').2 h
            · exact hMm e1 (mem_of_mem_erase h1') e2 (mem_of_mem_erase h2') hne
          · intro e he
            have heG := (mem_sdiff.mp he).1
            by_cases heq : e = (i1, c0)
            · rw [heq]; exact ⟨i0, mem_insert_self _ _, hgt⟩
            · have henA : e ∉ Avail := fun hA => (mem_sdiff.mp he).2 (mem_erase.mpr ⟨heq, hA⟩)
              obtain ⟨i', hi'M, hgt'⟩ := hrej e (mem_sdiff.mpr ⟨heG, henA⟩)
              by_cases hi'eq : (i', e.2) = (i1, c0)
              · have hc_eq : e.2 = c0 := congrArg Prod.snd hi'eq
                have hi'_eq : i' = i1 := congrArg Prod.fst hi'eq
                rw [hc_eq] at hgt' ⊢; rw [hi'_eq] at hgt'
                exact ⟨i0, mem_insert_self _ _, lt_trans hgt' hgt⟩
              · exact ⟨i', mem_insert_of_mem (mem_erase.mpr ⟨hi'eq, hi'M⟩), hgt'⟩
          · intro e he c' hc'
            rcases mem_insert.mp he with rfl | he'
            · exact hc0_max c' (mem_filter.mpr ⟨mem_univ _, mem_of_mem_erase hc'⟩)
            · exact hbest e (mem_of_mem_erase he') c' (mem_of_mem_erase hc')
        · -- c0 rejects i0!
          have hlt : ordC c0 i0 < ordC c0 i1 := by omega
          let Avail' := Avail.erase (i0, c0)
          have hA'card : Avail'.card = Avail.card - 1 := card_erase_of_mem hi0c0_A
          have hposA : 1 ≤ Avail.card := card_pos.mpr ⟨(i0, c0), hi0c0_A⟩
          refine ih Avail' M ?_ ((erase_subset _ _).trans hAG) hMm ?_ ?_ (by omega)
          · intro e he; exact mem_erase.mpr ⟨fun h => hi0c0_nM (h ▸ he), hMA he⟩
          · intro e he
            have heG := (mem_sdiff.mp he).1
            by_cases heq : e = (i0, c0)
            · rw [heq]; exact ⟨i1, hi1c0_M, hlt⟩
            · have henA : e ∉ Avail := fun hA => (mem_sdiff.mp he).2 (mem_erase.mpr ⟨heq, hA⟩)
              exact hrej e (mem_sdiff.mpr ⟨heG, henA⟩)
          · intro e he c' hc'; exact hbest e he c' (mem_of_mem_erase hc')
      · -- c0 is unmatched in M: match (i0, c0)!
        let M' := insert (i0, c0) M
        have hM'card : M'.card = M.card + 1 := card_insert_of_notMem hi0c0_nM
        have hM_lt_m : M.card < m := by
          have hinj : Set.InjOn Prod.fst (M : Set (Fin m × Fin k)) := fun a ha b hb heq => by
            by_contra hne; exact (hMm a (mem_coe.mp ha) b (mem_coe.mp hb) hne).1 heq
          have hsub : M.image Prod.fst ⊆ Finset.univ.erase i0 := fun i hi => by
            obtain ⟨e, heM, rfl⟩ := mem_image.mp hi
            exact mem_erase.mpr ⟨fun h => hi0_unm ⟨e.2, h ▸ heM⟩, mem_univ _⟩
          calc M.card = (M.image Prod.fst).card := (card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ.erase i0).card := card_le_card hsub
            _ < m := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; have := i0.2; omega
        refine ih Avail M' (insert_subset hi0c0_A hMA) hAG ?_ ?_ ?_ (by omega)
        · intro e1 h1 e2 h2 hne
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact ⟨fun h => hi0_unm ⟨e2.2, by dsimp only at h; exact (Prod.ext h rfl : (i0, e2.2) = e2) ▸ h2'⟩,
              fun h => hc0_m ⟨e2.1, by dsimp only at h; exact (Prod.ext rfl h : (e2.1, c0) = e2) ▸ h2'⟩⟩
          · exact ⟨fun h => hi0_unm ⟨e1.2, by dsimp only at h; exact (Prod.ext h.symm rfl : (i0, e1.2) = e1) ▸ h1'⟩,
              fun h => hc0_m ⟨e1.1, by dsimp only at h; exact (Prod.ext rfl h.symm : (e1.1, c0) = e1) ▸ h1'⟩⟩
          · exact hMm e1 h1' e2 h2' hne
        · intro e he; obtain ⟨i', hi'M, hgt'⟩ := hrej e he
          exact ⟨i', mem_insert_of_mem hi'M, hgt'⟩
        · intro e he c' hc'
          rcases mem_insert.mp he with rfl | he'
          · exact hc0_max c' (mem_filter.mpr ⟨mem_univ _, hc'⟩)
          · exact hbest e he' c' hc'
    · -- No unmatched left vertex has any edge in Avail -> M is stable!
      push Not at hex
      refine ⟨M, hMA.trans hAG, hMm, fun e he => ?_⟩
      have heG := (mem_sdiff.mp he).1; have henM := (mem_sdiff.mp he).2
      by_cases heA : e ∈ Avail
      · left
        obtain ⟨c', hc'M⟩ := hex e.1 ⟨e.2, heA⟩
        have hle := hbest (e.1, c') hc'M e.2 heA
        have hne : c' ≠ e.2 := fun h => henM ((Prod.ext rfl h : (e.1, c') = e) ▸ hc'M)
        have hord_ne := hordW_inj e.1 c' e.2 (hAG (hMA hc'M)) heG hne
        dsimp only at hle
        exact ⟨c', hc'M, by omega⟩
      · exact Or.inr (hrej e (mem_sdiff.mpr ⟨heG, heA⟩))

set_option maxHeartbeats 2400000 in
/-- Bondy-Boppana-Siegel / Galvin kernel lemma for bipartite list-edge-coloring:
if `ordW`, `ordC` are strict local priority orders with `outdeg_W(e) + outdeg_C(e) < (L e).card`
for every `e ∈ G`, then `G` admits a proper `L`-list-edge-coloring. -/
lemma bipartite_list_edge_color_of_kernel {m k : ℕ} {α : Type*} [DecidableEq α] [Inhabited α]
    (G : Finset (Fin m × Fin k))
    (L : Fin m × Fin k → Finset α)
    (ordW : Fin m → Fin k → ℕ)
    (ordC : Fin k → Fin m → ℕ)
    (hordW_inj : ∀ i : Fin m, ∀ c₁ c₂ : Fin k, (i, c₁) ∈ G → (i, c₂) ∈ G → c₁ ≠ c₂ → ordW i c₁ ≠ ordW i c₂)
    (hordC_inj : ∀ c : Fin k, ∀ i₁ i₂ : Fin m, (i₁, c) ∈ G → (i₂, c) ∈ G → i₁ ≠ i₂ → ordC c i₁ ≠ ordC c i₂)
    (hker : ∀ e ∈ G,
      (G.filter fun e' => e'.1 = e.1 ∧ ordW e.1 e'.2 > ordW e.1 e.2).card +
      (G.filter fun e' => e'.2 = e.2 ∧ ordC e.2 e'.1 > ordC e.2 e.1).card < (L e).card) :
    ∃ col : Fin m × Fin k → α,
      (∀ e ∈ G, col e ∈ L e) ∧
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → col e₁ ≠ col e₂) := by
  suffices h : ∀ n : ℕ, ∀ H : Finset (Fin m × Fin k), ∀ L' : Fin m × Fin k → Finset α,
      H ⊆ G → (∑ e ∈ H, (L' e).card) ≤ n →
      (∀ e ∈ H,
        (H.filter fun e' => e'.1 = e.1 ∧ ordW e.1 e'.2 > ordW e.1 e.2).card +
        (H.filter fun e' => e'.2 = e.2 ∧ ordC e.2 e'.1 > ordC e.2 e.1).card < (L' e).card) →
      ∃ col : Fin m × Fin k → α,
        (∀ e ∈ H, col e ∈ L' e) ∧
        (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → col e₁ ≠ col e₂) by
    exact h (∑ e ∈ G, (L e).card) G L Subset.rfl le_rfl hker
  intro n
  induction n with
  | zero =>
    intro H L' _ hsum hHker
    have hHe : H = ∅ := by
      by_contra hne; obtain ⟨e0, he0⟩ := nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < (L' e0).card := Nat.lt_of_le_of_lt (Nat.zero_le _) (hHker e0 he0)
      have hle := single_le_sum (f := fun e => (L' e).card) (fun _ _ => Nat.zero_le _) he0
      omega
    exact ⟨fun _ => default, fun _ h => absurd (hHe ▸ h) (notMem_empty _),
      fun _ h => absurd (hHe ▸ h) (notMem_empty _)⟩
  | succ n ih =>
    intro H L' hHG hsum hHker
    by_cases hHe : H = ∅
    · exact ⟨fun _ => default, fun _ h => absurd (hHe ▸ h) (notMem_empty _),
        fun _ h => absurd (hHe ▸ h) (notMem_empty _)⟩
    · obtain ⟨e0, he0⟩ := nonempty_iff_ne_empty.mpr hHe
      obtain ⟨col0, hcol0⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) (hHker e0 he0))
      let H0 := H.filter fun e => col0 ∈ L' e
      have hH0_sub : H0 ⊆ H := filter_subset _ _
      have he0_H0 : e0 ∈ H0 := mem_filter.mpr ⟨he0, hcol0⟩
      obtain ⟨M, hMH0, hMmatch, hMstab⟩ := exists_stable_matching H0 ordW ordC
        (fun i c1 c2 h1 h2 hne => hordW_inj i c1 c2 (hHG (hH0_sub h1)) (hHG (hH0_sub h2)) hne)
        (fun c i1 i2 h1 h2 hne => hordC_inj c i1 i2 (hHG (hH0_sub h1)) (hHG (hH0_sub h2)) hne)
      have hM_ne : M.Nonempty := by
        by_contra hme; rw [not_nonempty_iff_eq_empty] at hme
        rcases hMstab e0 (mem_sdiff.mpr ⟨he0_H0, by rw [hme]; exact notMem_empty _⟩) with ⟨_, hm, _⟩ | ⟨_, hm, _⟩ <;>
          exact notMem_empty _ (hme ▸ hm)
      let H' := H \ M
      let L'' : Fin m × Fin k → Finset α := fun e => (L' e).erase col0
      have hsum_lt : ∑ e ∈ H', (L'' e).card < ∑ e ∈ H, (L' e).card := by
        have hMsubH : M ⊆ H := hMH0.trans hH0_sub
        have hun : H' ∪ M = H := sdiff_union_of_subset hMsubH
        have hdj : Disjoint H' M := disjoint_sdiff_self_left
        rw [← hun, sum_union hdj]
        have hle1 : ∑ e ∈ H', (L'' e).card ≤ ∑ e ∈ H', (L' e).card :=
          sum_le_sum fun e _ => card_le_card (erase_subset _ _)
        obtain ⟨em, hem⟩ := hM_ne
        have hposM : 0 < ∑ e ∈ M, (L' e).card := by
          have h1 : 0 < (L' em).card := card_pos.mpr ⟨col0, (mem_filter.mp (hMH0 hem)).2⟩
          have h2 := single_le_sum (f := fun e => (L' e).card) (fun _ _ => Nat.zero_le _) hem
          omega
        omega
      have hH'ker : ∀ e ∈ H',
          (H'.filter fun e' => e'.1 = e.1 ∧ ordW e.1 e'.2 > ordW e.1 e.2).card +
          (H'.filter fun e' => e'.2 = e.2 ∧ ordC e.2 e'.1 > ordC e.2 e.1).card < (L'' e).card := fun e he => by
        have heH := (mem_sdiff.mp he).1; have henM := (mem_sdiff.mp he).2
        have horig := hHker e heH
        by_cases hmem : col0 ∈ L' e
        · have heH0 : e ∈ H0 := mem_filter.mpr ⟨heH, hmem⟩
          have hL''card : (L'' e).card = (L' e).card - 1 := card_erase_of_mem hmem
          have hsub1 : (H'.filter fun e' => e'.1 = e.1 ∧ ordW e.1 e'.2 > ordW e.1 e.2) ⊆
              H.filter fun e' => e'.1 = e.1 ∧ ordW e.1 e'.2 > ordW e.1 e.2 :=
            filter_subset_filter _ sdiff_subset
          have hsub2 : (H'.filter fun e' => e'.2 = e.2 ∧ ordC e.2 e'.1 > ordC e.2 e.1) ⊆
              H.filter fun e' => e'.2 = e.2 ∧ ordC e.2 e'.1 > ordC e.2 e.1 :=
            filter_subset_filter _ sdiff_subset
          rcases hMstab e (mem_sdiff.mpr ⟨heH0, henM⟩) with ⟨c', hc'M, hgt⟩ | ⟨i', hi'M, hgt⟩
          · have hlt1 : (H'.filter fun e' => e'.1 = e.1 ∧ ordW e.1 e'.2 > ordW e.1 e.2).card <
                (H.filter fun e' => e'.1 = e.1 ∧ ordW e.1 e'.2 > ordW e.1 e.2).card :=
              card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, fun heq => by
                have hin : (e.1, c') ∈ H.filter fun e' => e'.1 = e.1 ∧ ordW e.1 e'.2 > ordW e.1 e.2 :=
                  mem_filter.mpr ⟨hH0_sub (hMH0 hc'M), rfl, hgt⟩
                exact (mem_sdiff.mp (mem_filter.mp (heq ▸ hin)).1).2 hc'M⟩)
            have hle2 := card_le_card hsub2
            omega
          · have hlt2 : (H'.filter fun e' => e'.2 = e.2 ∧ ordC e.2 e'.1 > ordC e.2 e.1).card <
                (H.filter fun e' => e'.2 = e.2 ∧ ordC e.2 e'.1 > ordC e.2 e.1).card :=
              card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, fun heq => by
                have hin : (i', e.2) ∈ H.filter fun e' => e'.2 = e.2 ∧ ordC e.2 e'.1 > ordC e.2 e.1 :=
                  mem_filter.mpr ⟨hH0_sub (hMH0 hi'M), rfl, hgt⟩
                exact (mem_sdiff.mp (mem_filter.mp (heq ▸ hin)).1).2 hi'M⟩)
            have hle1 := card_le_card hsub1
            omega
        · have hL''eq : L'' e = L' e := erase_eq_of_notMem hmem
          rw [hL''eq]
          have hle1 := card_le_card (filter_subset_filter (fun e' => e'.1 = e.1 ∧ ordW e.1 e'.2 > ordW e.1 e.2) (sdiff_subset (s := H) (t := M)))
          have hle2 := card_le_card (filter_subset_filter (fun e' => e'.2 = e.2 ∧ ordC e.2 e'.1 > ordC e.2 e.1) (sdiff_subset (s := H) (t := M)))
          dsimp only [H']
          omega
      obtain ⟨col', hcol'm, hcol'p⟩ := ih H' L'' (sdiff_subset.trans hHG) (by omega) hH'ker
      refine ⟨fun e => if e ∈ M then col0 else col' e, fun e he => ?_, fun e1 h1 e2 h2 hne hadj => ?_⟩
      · dsimp only; by_cases heM : e ∈ M
        · rw [if_pos heM]; exact (mem_filter.mp (hMH0 heM)).2
        · rw [if_neg heM]; exact mem_of_mem_erase (hcol'm e (mem_sdiff.mpr ⟨he, heM⟩))
      · dsimp only; by_cases h1M : e1 ∈ M <;> by_cases h2M : e2 ∈ M
        · exfalso; have hdisj := hMmatch e1 h1M e2 h2M hne
          rcases hadj with h | h; exact hdisj.1 h; exact hdisj.2 h
        · rw [if_pos h1M, if_neg h2M]; intro heq
          exact (mem_erase.mp (hcol'm e2 (mem_sdiff.mpr ⟨h2, h2M⟩))).1 heq.symm
        · rw [if_neg h1M, if_pos h2M]; intro heq
          exact (mem_erase.mp (hcol'm e1 (mem_sdiff.mpr ⟨h1, h1M⟩))).1 heq
        · rw [if_neg h1M, if_neg h2M]
          exact hcol'p e1 (mem_sdiff.mpr ⟨h1, h1M⟩) e2 (mem_sdiff.mpr ⟨h2, h2M⟩) hne hadj

set_option maxHeartbeats 2400000 in
/-- Proper 2-edge-coloring in `Bool` of any finite bipartite graph `G ⊆ Fin m × Fin k` with `Δ(G) ≤ 2`,
plus an optional right vertex `c₀` of degree `≤ 1` forced to have no `true`-colored incident edge. -/
lemma bipartite_edge_2color_deg_le2 {m k : ℕ}
    (G : Finset (Fin m × Fin k))
    (hdW : ∀ i : Fin m, (G.filter fun e => e.1 = i).card ≤ 2)
    (hdC : ∀ c : Fin k, (G.filter fun e => e.2 = c).card ≤ 2)
    (c0 : Fin k) :
    ∃ col : Fin m × Fin k → Bool,
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → col e₁ ≠ col e₂) ∧
      ((G.filter fun e => e.2 = c0).card ≤ 1 → ∀ e ∈ G, e.2 = c0 → col e = false) := by
  -- First prove plain 2-colorability by induction on G.card
  have h2col : ∀ n : ℕ, ∀ H : Finset (Fin m × Fin k), H.card = n →
      (∀ i : Fin m, (H.filter fun e => e.1 = i).card ≤ 2) →
      (∀ c : Fin k, (H.filter fun e => e.2 = c).card ≤ 2) →
      ∃ col : Fin m × Fin k → Bool,
        ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → col e₁ ≠ col e₂ := by
    intro n
    induction n with
    | zero =>
      intro H hH0 _ _
      have hHe := card_eq_zero.mp hH0
      exact ⟨fun _ => false, fun _ h => absurd (hHe ▸ h) (notMem_empty _)⟩
    | succ n ih =>
      intro H hHn hH_W hH_C
      obtain ⟨e0, he0⟩ := card_pos.mp (by omega : 0 < H.card)
      let H' := H.erase e0
      have hH'n : H'.card = n := by rw [card_erase_of_mem he0, hHn]; omega
      obtain ⟨col, hcol⟩ := ih H' hH'n
        (fun i => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hH_W i))
        (fun c => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hH_C c))
      -- In H', e0.1 and e0.2 each have degree <= 1!
      have hd1_W : (H'.filter fun e => e.1 = e0.1).card ≤ 1 := by
        have h1 : (H'.filter fun e => e.1 = e0.1) = (H.filter fun e => e.1 = e0.1).erase e0 := by
          ext e; simp only [H', mem_filter, mem_erase]; tauto
        have hmem : e0 ∈ H.filter fun e => e.1 = e0.1 := mem_filter.mpr ⟨he0, rfl⟩
        rw [h1, card_erase_of_mem hmem]
        have := hH_W e0.1; omega
      have hd1_C : (H'.filter fun e => e.2 = e0.2).card ≤ 1 := by
        have h1 : (H'.filter fun e => e.2 = e0.2) = (H.filter fun e => e.2 = e0.2).erase e0 := by
          ext e; simp only [H', mem_filter, mem_erase]; tauto
        have hmem : e0 ∈ H.filter fun e => e.2 = e0.2 := mem_filter.mpr ⟨he0, rfl⟩
        rw [h1, card_erase_of_mem hmem]
        have := hH_C e0.2; omega
      by_cases hfree : ∃ b : Bool, (∀ e ∈ H', (e.1 = e0.1 ∨ e.2 = e0.2) → col e ≠ b)
      · obtain ⟨b, hb⟩ := hfree
        refine ⟨fun e => if e = e0 then b else col e, fun e1 h1 e2 h2 hne hadj => ?_⟩
        dsimp only; by_cases h10 : e1 = e0 <;> by_cases h20 : e2 = e0
        · exact absurd (h10.trans h20.symm) hne
        · rw [if_pos h10, if_neg h20]; subst h10
          exact (hb e2 (mem_erase.mpr ⟨h20, h2⟩) (hadj.imp Eq.symm Eq.symm)).symm
        · rw [if_neg h10, if_pos h20]; subst h20
          exact hb e1 (mem_erase.mpr ⟨h10, h1⟩) hadj
        · rw [if_neg h10, if_neg h20]
          exact hcol e1 (mem_erase.mpr ⟨h10, h1⟩) e2 (mem_erase.mpr ⟨h20, h2⟩) hne hadj
      · -- Both false and true appear at e0.1 / e0.2; so e0.1 has unique edge eW and e0.2 has unique edge eC with col eW ≠ col eC!
        push Not at hfree
        obtain ⟨eF, heF, hFadj, hFcol⟩ := hfree false
        obtain ⟨eT, heT, hTadj, hTcol⟩ := hfree true
        -- Define reachability in H' on vertices Sum (Fin m) (Fin k)
        let adjV : Sum (Fin m) (Fin k) → Sum (Fin m) (Fin k) → Prop := fun x y =>
          match x, y with
          | Sum.inl i, Sum.inr c => (i, c) ∈ H'
          | Sum.inr c, Sum.inl i => (i, c) ∈ H'
          | _, _ => False
        -- Helper: along any path in H', if you step via col-alternating edges, parity matches color!
        -- Actually, in a proper 2-coloring of a bipartite graph H' (Δ <= 2), every edge in the connected
        -- component of Sum.inl e0.1 starting from eW (color bW) determines the color of every vertex-edge!
        -- Prove: along ANY path in H' from x to y (with edges e_start at x and e_end at y):
        -- Even simpler: prove parity invariant on ReflTransGen adjV from Sum.inl e0.1!
        -- Define P(v) : if v = Sum.inl i, any edge (i, c) ∈ H' entering from the path has...
        -- Actually even cleaner: define Reach using ONLY edges of H' with proper alternating-color step!
        -- Since H' has Δ <= 2 and col is proper on H', EVERY vertex in H' has at most ONE false edge and ONE true edge!
        -- So in H', EVERY edge incident to a vertex v of the path alternates false/true!
        -- Prove by ReflTransGen induction from (Sum.inl e0.1) that for any edge e ∈ H' with Sum.inl e.1 reachable
        -- (wait: if we define side-color invariant):
        -- Let b0 := col eW (the color of the unique edge at e0.1)!
        --Wait: find eW (at e0.1) and eC (at e0.2) explicitly!
        have hexW : ∃ eW ∈ H', eW.1 = e0.1 := by
          rcases hFadj with h1 | h2
          · exact ⟨eF, heF, h1⟩
          · rcases hTadj with h3 | h4
            · exact ⟨eT, heT, h3⟩
            · exfalso
              have heq := Finset.card_le_one.mp hd1_C eF (mem_filter.mpr ⟨heF, h2⟩) eT (mem_filter.mpr ⟨heT, h4⟩)
              rw [heq] at hFcol; exact absurd (hFcol.symm.trans hTcol) (by decide)
        have hexC : ∃ eC ∈ H', eC.2 = e0.2 := by
          rcases hFadj with h1 | h2
          · rcases hTadj with h3 | h4
            · exfalso
              have heq := Finset.card_le_one.mp hd1_W eF (mem_filter.mpr ⟨heF, h1⟩) eT (mem_filter.mpr ⟨heT, h3⟩)
              rw [heq] at hFcol; exact absurd (hFcol.symm.trans hTcol) (by decide)
            · exact ⟨eT, heT, h4⟩
          · exact ⟨eF, heF, h2⟩
        obtain ⟨eW, heW, heW1⟩ := hexW
        obtain ⟨eC, heC, heC2⟩ := hexC
        have hcol_WC : col eW ≠ col eC := by
          have h1 : ∀ e ∈ H', e.1 = e0.1 → e = eW := fun e he h =>
            Finset.card_le_one.mp hd1_W e (mem_filter.mpr ⟨he, h⟩) eW (mem_filter.mpr ⟨heW, heW1⟩)
          have h2 : ∀ e ∈ H', e.2 = e0.2 → e = eC := fun e he h =>
            Finset.card_le_one.mp hd1_C e (mem_filter.mpr ⟨he, h⟩) eC (mem_filter.mpr ⟨heC, heC2⟩)
          have hF' : eF = eW ∨ eF = eC := hFadj.imp (h1 eF heF) (h2 eF heF)
          have hT' : eT = eW ∨ eT = eC := hTadj.imp (h1 eT heT) (h2 eT heT)
          rcases hF' with rfl | rfl <;> rcases hT' with rfl | rfl <;> simp_all
        -- Reachable edges in H' starting from eW (two edges in H' are adjacent if they share .1 or .2)
        -- Key invariant on alternating walk starting at eW with first step at eW.2 (since e0.1 has deg 1 in H'!):
        -- Define ReachE : (Fin m × Fin k) → Prop as edges reachable from eW in H' via sharing .1 or .2!
        -- Prove: EVERY edge e in the component of eW satisfies:
        --   (if col e = col eW then e.2 ≠ e0.2? No: eC has col eC ≠ col eW!)
        -- Wait: prove by induction on a walk from eW that:
        --   At step 0: e = eW, col e = col eW, and if e' = eC then col e' ≠ col eW -> wait!
        --   In a bipartite graph with Δ <= 2, ANY vertex reached from Sum.inl e0.1 has a UNIQUE distance mod 2:
        --   Sum.inl i is at EVEN distance from Sum.inl e0.1, Sum.inr c is at ODD distance from Sum.inl e0.1!
        --   WAIT: along a simple path starting at Sum.inl e0.1 (deg 1 in H'!), EVERY edge (i, c) on the path has
        --   col (i, c) = col eW if we entered i BEFORE c, and col (i, c) = !col eW if we entered c BEFORE i!
        --   Even simpler: define `Reach : Sum (Fin m) (Fin k) → Prop` via DIRECTED alternating steps:
        --     Sum.inl i → Sum.inr c via edge (i, c) ∈ H' with col (i, c) = col eW!
        --     Sum.inr c → Sum.inl i via edge (i, c) ∈ H' with col (i, c) = !col eW!
        --   LOOK HOW INSANELY CLEAN THAT IS!!
        let stepA : Sum (Fin m) (Fin k) → Sum (Fin m) (Fin k) → Prop := fun x y =>
          match x, y with
          | Sum.inl i, Sum.inr c => (i, c) ∈ H' ∧ col (i, c) = col eW
          | Sum.inr c, Sum.inl i => (i, c) ∈ H' ∧ col (i, c) = !(col eW)
          | _, _ => False
        let Reach : Sum (Fin m) (Fin k) → Prop := fun v => Relation.ReflTransGen stepA (Sum.inl e0.1) v
        -- KEY PROPERTY 1: Can Sum.inr e0.2 be in Reach?!
        -- YES? Wait: if Sum.inr e0.2 ∈ Reach, then it was entered via (i, e0.2) ∈ H' with col (i, e0.2) = col eW!
        -- IMPOSSIBLE!! Because the UNIQUE edge of H' at e0.2 is eC, and col eC ≠ col eW!!
        have hnotR_c0 : ¬ Reach (Sum.inr e0.2) := by
          intro hR
          cases hR with
          | tail hprev hstep =>
            rename_i prev
            cases prev with
            | inl i =>
              have h1 : (i, e0.2) ∈ H' := hstep.1
              have h2 : col (i, e0.2) = col eW := hstep.2
              have heq : (i, e0.2) = eC :=
                Finset.card_le_one.mp hd1_C (i, e0.2) (mem_filter.mpr ⟨h1, rfl⟩) eC (mem_filter.mpr ⟨heC, heC2⟩)
              rw [heq] at h2; exact hcol_WC h2.symm
            | inr c => exact hstep
        -- KEY PROPERTY 2: For any edge e ∈ H', Reach (Sum.inl e.1) ↔ Reach (Sum.inr e.2)!!
        -- Wait: check BOTH directions!
        --   (→) If Reach (Sum.inl e.1):
        --     - If col e = col eW: stepA (Sum.inl e.1) (Sum.inr e.2) holds -> Reach (Sum.inr e.2)!
        --     - If col e = !col eW: since e.1 ≠ e0.1 (unique edge at e0.1 is eW with col eW!),
        --       Sum.inl e.1 was entered via some (e.1, c') ∈ H' with col (e.1, c') = !col eW!
        --       By properness of col at e.1, c' = e.2! So Sum.inr e.2 was the predecessor -> Reach (Sum.inr e.2)!
        --   (←) If Reach (Sum.inr e.2):
        --     - If col e = !col eW: stepA (Sum.inr e.2) (Sum.inl e.1) holds -> Reach (Sum.inl e.1)!
        --     - If col e = col eW: Sum.inr e.2 was entered via some (i', e.2) ∈ H' with col (i', e.2) = col eW!
        --       By properness of col at e.2, i' = e.1! So Sum.inl e.1 was the predecessor -> Reach (Sum.inl e.1)!
        -- WHOA!! THAT'S LITERALLY 15 LINES AND ZERO GRAPH THEORY NEEDED!!
        have hReach_iff : ∀ e ∈ H', Reach (Sum.inl e.1) ↔ Reach (Sum.inr e.2) := fun e he => by
          constructor
          · intro hR1
            by_cases hcb : col e = col eW
            · exact Relation.ReflTransGen.tail hR1 ⟨he, hcb⟩
            · have hcb' : col e = !(col eW) := by cases h1 : col e <;> cases h2 : col eW <;> simp_all
              rcases Relation.ReflTransGen.cases_tail hR1 with heq | ⟨prev, hprev, hstep⟩
              · have h1 : e.1 = e0.1 := Sum.inl.inj heq
                have heqeW : e = eW :=
                  Finset.card_le_one.mp hd1_W e (mem_filter.mpr ⟨he, h1⟩) eW (mem_filter.mpr ⟨heW, heW1⟩)
                exact absurd (heqeW ▸ rfl) hcb
              · cases prev with
                | inl _ => exact False.elim hstep
                | inr c' =>
                  have h1 : (e.1, c') ∈ H' := hstep.1
                  have h2 : col (e.1, c') = !(col eW) := hstep.2
                  have hceq : (e.1, c') = e := by
                    by_contra hne
                    exact hcol (e.1, c') h1 e he hne (Or.inl rfl) (h2.trans hcb'.symm)
                  exact congrArg (fun x : Fin m × Fin k => Sum.inr x.2) hceq ▸ hprev
          · intro hR2
            by_cases hcb : col e = col eW
            · cases hR2 with
              | tail hprev hstep =>
                rename_i prev
                cases prev with
                | inr _ => exact False.elim hstep
                | inl i' =>
                  have h1 : (i', e.2) ∈ H' := hstep.1
                  have h2 : col (i', e.2) = col eW := hstep.2
                  have hieq : (i', e.2) = e := by
                    by_contra hne
                    exact hcol (i', e.2) h1 e he hne (Or.inr rfl) (h2.trans hcb.symm)
                  exact congrArg (fun x : Fin m × Fin k => Sum.inl x.1) hieq ▸ hprev
            · have hcb' : col e = !(col eW) := by cases h1 : col e <;> cases h2 : col eW <;> simp_all
              exact Relation.ReflTransGen.tail hR2 ⟨he, hcb'⟩
        -- Flip col on all edges of H' in Reach, and give e0 color `col eW`!
        let col' : Fin m × Fin k → Bool := fun e =>
          if e = e0 then col eW else if Reach (Sum.inl e.1) then !(col e) else col e
        refine ⟨col', fun e1 h1 e2 h2 hne hadj => ?_⟩
        dsimp only [col']
        by_cases h10 : e1 = e0 <;> by_cases h20 : e2 = e0
        · exact absurd (h10.trans h20.symm) hne
        · rw [if_pos h10, if_neg h20]; subst h10
          have h2' : e2 ∈ H' := mem_erase.mpr ⟨h20, h2⟩
          rcases hadj with ha | ha
          · have he2W : e2 = eW :=
              Finset.card_le_one.mp hd1_W e2 (mem_filter.mpr ⟨h2', ha.symm⟩) eW (mem_filter.mpr ⟨heW, heW1⟩)
            have hR : Reach (Sum.inl e2.1) := by rw [← ha]
            rw [if_pos hR, he2W]; cases col eW <;> decide
          · have he2C : e2 = eC :=
              Finset.card_le_one.mp hd1_C e2 (mem_filter.mpr ⟨h2', ha.symm⟩) eC (mem_filter.mpr ⟨heC, heC2⟩)
            have hnR : ¬ Reach (Sum.inl e2.1) := fun hR =>
              hnotR_c0 (ha ▸ (hReach_iff e2 h2').mp hR)
            rw [if_neg hnR, he2C]; exact hcol_WC
        · rw [if_neg h10, if_pos h20]; subst h20
          have h1' : e1 ∈ H' := mem_erase.mpr ⟨h10, h1⟩
          rcases hadj with ha | ha
          · have he1W : e1 = eW :=
              Finset.card_le_one.mp hd1_W e1 (mem_filter.mpr ⟨h1', ha⟩) eW (mem_filter.mpr ⟨heW, heW1⟩)
            have hR : Reach (Sum.inl e1.1) := by rw [ha]
            rw [if_pos hR, he1W]; cases col eW <;> decide
          · have he1C : e1 = eC :=
              Finset.card_le_one.mp hd1_C e1 (mem_filter.mpr ⟨h1', ha⟩) eC (mem_filter.mpr ⟨heC, heC2⟩)
            have hnR : ¬ Reach (Sum.inl e1.1) := fun hR =>
              hnotR_c0 (ha ▸ (hReach_iff e1 h1').mp hR)
            rw [if_neg hnR, he1C]; exact hcol_WC.symm
        · rw [if_neg h10, if_neg h20]
          have h1' : e1 ∈ H' := mem_erase.mpr ⟨h10, h1⟩
          have h2' : e2 ∈ H' := mem_erase.mpr ⟨h20, h2⟩
          have hiff : Reach (Sum.inl e1.1) ↔ Reach (Sum.inl e2.1) := by
            rcases hadj with ha | ha
            · rw [ha]
            · exact (hReach_iff e1 h1').trans (by rw [ha]; exact (hReach_iff e2 h2').symm)
          have hne_c := hcol e1 h1' e2 h2' hne hadj
          by_cases hR : Reach (Sum.inl e1.1)
          · rw [if_pos hR, if_pos (hiff.mp hR)]
            cases h1c : col e1 <;> cases h2c : col e2 <;> simp_all
          · rw [if_neg hR, if_neg (mt hiff.mpr hR)]; exact hne_c
  -- Obtain a proper 2-coloring of G; if c0 has a true edge (when deg(c0) <= 1), flip all colors!
  obtain ⟨col, hcol⟩ := h2col G.card G rfl hdW hdC
  by_cases hc0_true : ∃ e ∈ G, e.2 = c0 ∧ col e = true
  · refine ⟨fun e => !(col e), fun e1 h1 e2 h2 hne hadj => ?_, fun hc0_le1 e he hec0 => ?_⟩
    · have := hcol e1 h1 e2 h2 hne hadj; cases h1c : col e1 <;> cases h2c : col e2 <;> simp_all
    · obtain ⟨e0, he0G, he0c0, he0T⟩ := hc0_true
      have heq : e = e0 := Finset.card_le_one.mp hc0_le1 e (mem_filter.mpr ⟨he, hec0⟩) e0 (mem_filter.mpr ⟨he0G, he0c0⟩)
      dsimp only; rw [heq, he0T]; rfl
  · push Not at hc0_true
    refine ⟨col, hcol, fun _ e he hec0 => ?_⟩
    exact Bool.eq_false_iff.mpr (hc0_true e he hec0)

set_option maxHeartbeats 2400000 in
/-- Mendelsohn-Dulmage theorem on a finite bipartite graph `G ⊆ Fin m × Fin k`:
if a matching `M₁ ⊆ G` covers `U ⊆ Fin m` and a matching `M₂ ⊆ G` covers `C ⊆ Fin k`,
then there is a matching `M ⊆ G` covering both `U` and `C`. -/
lemma mendelsohn_dulmage {m k : ℕ}
    (G : Finset (Fin m × Fin k))
    (U : Finset (Fin m)) (C : Finset (Fin k))
    (M₁ : Finset (Fin m × Fin k)) (hM1sub : M₁ ⊆ G)
    (hM1m : ∀ e₁ ∈ M₁, ∀ e₂ ∈ M₁, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hM1cov : ∀ i ∈ U, ∃ c : Fin k, (i, c) ∈ M₁)
    (M₂ : Finset (Fin m × Fin k)) (hM2sub : M₂ ⊆ G)
    (hM2m : ∀ e₁ ∈ M₂, ∀ e₂ ∈ M₂, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hM2cov : ∀ c ∈ C, ∃ i : Fin m, (i, c) ∈ M₂) :
    ∃ M ⊆ G,
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ i ∈ U, ∃ c : Fin k, (i, c) ∈ M) ∧
      (∀ c ∈ C, ∃ i : Fin m, (i, c) ∈ M) := by
  let step : Sum (Fin m) (Fin k) → Sum (Fin m) (Fin k) → Prop := fun x y =>
    match x, y with
    | Sum.inl i, Sum.inr c => (i, c) ∈ M₁ \ M₂
    | Sum.inr c, Sum.inl i => (i, c) ∈ M₂ \ M₁
    | _, _ => False
  let Reach : Sum (Fin m) (Fin k) → Prop := fun v =>
    ∃ i0 ∈ U, (¬ ∃ c : Fin k, (i0, c) ∈ M₂) ∧ Relation.ReflTransGen step (Sum.inl i0) v
  -- Helper: if e ∈ M₁ \ M₂ and Reach (Sum.inl e.1), then Reach (Sum.inr e.2)
  have hR_M1 : ∀ e ∈ M₁ \ M₂, Reach (Sum.inl e.1) → Reach (Sum.inr e.2) := fun e he ⟨i0, hi0U, hi0n2, hrt⟩ =>
    ⟨i0, hi0U, hi0n2, Relation.ReflTransGen.tail hrt he⟩
  -- Helper: if e ∈ M₂ \ M₁ and Reach (Sum.inr e.2), then Reach (Sum.inl e.1)
  have hR_M2 : ∀ e ∈ M₂ \ M₁, Reach (Sum.inr e.2) → Reach (Sum.inl e.1) := fun e he ⟨i0, hi0U, hi0n2, hrt⟩ =>
    ⟨i0, hi0U, hi0n2, Relation.ReflTransGen.tail hrt he⟩
  -- Helper: if Reach (Sum.inr c), then ∃ i, (i, c) ∈ M₁ \ M₂ and Reach (Sum.inl i)!
  have hR_inr : ∀ c : Fin k, Reach (Sum.inr c) → ∃ i : Fin m, (i, c) ∈ M₁ \ M₂ ∧ Reach (Sum.inl i) := by
    intro c ⟨i0, hi0U, hi0n2, hrt⟩
    cases hrt with
    | tail hprev hstep =>
      rename_i prev
      cases prev with
      | inl i => exact ⟨i, hstep, i0, hi0U, hi0n2, hprev⟩
      | inr _ => exact False.elim hstep
  -- Helper: if Reach (Sum.inl i) and e ∈ M₂ \ M₁ with e.1 = i, then Reach (Sum.inr e.2)!
  have hR_inl_M2 : ∀ e ∈ M₂ \ M₁, Reach (Sum.inl e.1) → Reach (Sum.inr e.2) := by
    intro e he ⟨i0, hi0U, hi0n2, hrt⟩
    cases hrt with
    | refl => exact absurd ⟨e.2, (mem_sdiff.mp he).1⟩ hi0n2
    | tail hprev hstep =>
      rename_i prev
      cases prev with
      | inl _ => exact False.elim hstep
      | inr c' =>
        have heq : (e.1, c') = e := by
          by_contra hne
          exact (hM2m (e.1, c') (mem_sdiff.mp hstep).1 e (mem_sdiff.mp he).1 hne).1 rfl
        exact ⟨i0, hi0U, hi0n2, congrArg (fun x : Fin m × Fin k => Sum.inr x.2) heq ▸ hprev⟩
  let M : Finset (Fin m × Fin k) :=
    (M₁ ∩ M₂) ∪ ((M₁ \ M₂).filter fun e => Reach (Sum.inl e.1)) ∪ ((M₂ \ M₁).filter fun e => ¬ Reach (Sum.inl e.1))
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · exact hM1sub (mem_inter.mp h1).1
      · exact hM1sub (mem_sdiff.mp (mem_filter.mp h2).1).1
    · exact hM2sub (mem_sdiff.mp (mem_filter.mp h3).1).1
  · -- Matching property
    intro e1 h1 e2 h2 hne
    have hmem_cases : ∀ e ∈ M,
        (e ∈ M₁ ∩ M₂) ∨ (e ∈ M₁ \ M₂ ∧ Reach (Sum.inl e.1)) ∨ (e ∈ M₂ \ M₁ ∧ ¬ Reach (Sum.inl e.1)) := fun e he => by
      rcases mem_union.mp he with h12 | h3
      · rcases mem_union.mp h12 with ha | hb
        · exact Or.inl ha
        · exact Or.inr (Or.inl (mem_filter.mp hb))
      · exact Or.inr (Or.inr (mem_filter.mp h3))
    rcases hmem_cases e1 h1 with ha1 | ⟨hb1, hR1⟩ | ⟨hc1, hnR1⟩ <;>
      rcases hmem_cases e2 h2 with ha2 | ⟨hb2, hR2⟩ | ⟨hc2, hnR2⟩
    · exact hM1m e1 (mem_inter.mp ha1).1 e2 (mem_inter.mp ha2).1 hne
    · exact hM1m e1 (mem_inter.mp ha1).1 e2 (mem_sdiff.mp hb2).1 hne
    · exact hM2m e1 (mem_inter.mp ha1).2 e2 (mem_sdiff.mp hc2).1 hne
    · exact hM1m e1 (mem_sdiff.mp hb1).1 e2 (mem_inter.mp ha2).1 hne
    · exact hM1m e1 (mem_sdiff.mp hb1).1 e2 (mem_sdiff.mp hb2).1 hne
    · refine ⟨fun h => hnR2 (h ▸ hR1), fun h => ?_⟩
      have hR_c : Reach (Sum.inr e2.2) := h ▸ hR_M1 e1 hb1 hR1
      exact hnR2 (hR_M2 e2 hc2 hR_c)
    · exact hM2m e1 (mem_sdiff.mp hc1).1 e2 (mem_inter.mp ha2).2 hne
    · refine ⟨fun h => hnR1 (h.symm ▸ hR2), fun h => ?_⟩
      have hR_c : Reach (Sum.inr e1.2) := h.symm ▸ hR_M1 e2 hb2 hR2
      exact hnR1 (hR_M2 e1 hc1 hR_c)
    · exact hM2m e1 (mem_sdiff.mp hc1).1 e2 (mem_sdiff.mp hc2).1 hne
  · -- Covers U
    intro i hiU
    obtain ⟨c1, hc1M1⟩ := hM1cov i hiU
    by_cases h12 : (i, c1) ∈ M₂
    · exact ⟨c1, mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hc1M1, h12⟩))⟩
    · by_cases hR : Reach (Sum.inl i)
      · exact ⟨c1, mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc1M1, h12⟩, hR⟩))⟩
      · have hex2 : ∃ c2 : Fin k, (i, c2) ∈ M₂ := by
          by_contra hno; exact hR ⟨i, hiU, hno, Relation.ReflTransGen.refl⟩
        obtain ⟨c2, hc2M2⟩ := hex2
        have hn1 : (i, c2) ∉ M₁ := fun hm1 => by
          have heq : (i, c2) = (i, c1) := by
            by_contra hne; exact (hM1m (i, c2) hm1 (i, c1) hc1M1 hne).1 rfl
          exact h12 (heq ▸ hc2M2)
        exact ⟨c2, mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc2M2, hn1⟩, hR⟩)⟩
  · -- Covers C
    intro c hcC
    obtain ⟨i2, hi2M2⟩ := hM2cov c hcC
    by_cases h21 : (i2, c) ∈ M₁
    · exact ⟨i2, mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h21, hi2M2⟩))⟩
    · by_cases hR : Reach (Sum.inl i2)
      · have hRc : Reach (Sum.inr c) := hR_inl_M2 (i2, c) (mem_sdiff.mpr ⟨hi2M2, h21⟩) hR
        obtain ⟨i1, hi1_sd, hRi1⟩ := hR_inr c hRc
        exact ⟨i1, mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi1_sd, hRi1⟩))⟩
      · exact ⟨i2, mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi2M2, h21⟩, hR⟩)⟩

set_option maxHeartbeats 3200000 in
/-- Master `k = 8` bipartite list-edge-coloring lemma for `G_sched`:
given a matching `M_0 ⊆ G` avoiding `eff = 1` vertices and covering all degree-3 left vertices
and all `load = 7` colors in `Fin 7`, constructs a proper `L`-list-edge-coloring of `G`. -/
lemma k8_color_sched_of_M0 {m : ℕ}
    (G : Finset (Fin m × Fin 8))
    (w : Fin 8 → ℕ)
    (hw7 : w ⟨7, by omega⟩ = 0)
    (hw_ge3 : ∀ c : Fin 8, c.1 < 7 → 3 ≤ w c)
    (c0 : Fin 8)
    (hw_le4 : ∀ c : Fin 8, c ≠ c0 → w c ≤ 4)
    (hw_c0 : w c0 ≤ 5)
    (eff : Fin m → ℕ) (heff : ∀ i : Fin m, eff i ≤ 1)
    (hdW : ∀ i : Fin m, (G.filter fun e => e.1 = i).card + eff i ≤ 3)
    (hdC : ∀ c : Fin 8, (G.filter fun e => e.2 = c).card + w c ≤ 7)
    (hdC7 : (G.filter fun e => e.2 = ⟨7, by omega⟩).card ≤ 5)
    (L : Fin m × Fin 8 → Finset (Fin 13))
    (hL : ∀ e ∈ G, min 6 (7 - w e.2) - eff e.1 ≤ (L e).card)
    (M0 : Finset (Fin m × Fin 8)) (hM0sub : M0 ⊆ G)
    (hM0match : ∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hM0_eff0 : ∀ e ∈ M0, eff e.1 = 0)
    (hM0_U3 : ∀ i : Fin m, (G.filter fun e => e.1 = i).card = 3 → ∃ c : Fin 8, (i, c) ∈ M0)
    (hM0_C7 : ∀ c : Fin 8, c.1 < 7 → (G.filter fun e => e.2 = c).card + w c = 7 → ∃ i : Fin m, (i, c) ∈ M0) :
    ∃ col : Fin m × Fin 8 → Fin 13,
      (∀ e ∈ G, col e ∈ L e) ∧
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → col e₁ ≠ col e₂) := by
  let G1 := G \ M0
  have hG1_W : ∀ i : Fin m, (G1.filter fun e => e.1 = i).card ≤ 2 := fun i => by
    have hle := hdW i
    by_cases h3 : (G.filter fun e => e.1 = i).card = 3
    · obtain ⟨c, hcM⟩ := hM0_U3 i h3
      have hsub : (G1.filter fun e => e.1 = i) ⊆ (G.filter fun e => e.1 = i).erase (i, c) := fun e he =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp he).1).2 (h ▸ hcM),
          mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩⟩
      have hmem : (i, c) ∈ G.filter fun e => e.1 = i := mem_filter.mpr ⟨hM0sub hcM, rfl⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hmem, h3])
    · exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (by omega)
  have hG1_C : ∀ c : Fin 8, c.1 < 7 → (G1.filter fun e => e.2 = c).card + w c ≤ 6 := fun c hc7 => by
    have hle := hdC c
    by_cases h7 : (G.filter fun e => e.2 = c).card + w c = 7
    · obtain ⟨i, hiM⟩ := hM0_C7 c hc7 h7
      have hsub : (G1.filter fun e => e.2 = c) ⊆ (G.filter fun e => e.2 = c).erase (i, c) := fun e he =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp he).1).2 (h ▸ hiM),
          mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩⟩
      have hmem : (i, c) ∈ G.filter fun e => e.2 = c := mem_filter.mpr ⟨hM0sub hiM, rfl⟩
      have hpos : 1 ≤ (G.filter fun e => e.2 = c).card := card_pos.mpr ⟨(i, c), hmem⟩
      have h1 := (card_le_card hsub).trans (le_of_eq (card_erase_of_mem hmem))
      omega
    · have h1 : (G1.filter fun e => e.2 = c).card ≤ (G.filter fun e => e.2 = c).card :=
        card_le_card (filter_subset_filter _ sdiff_subset)
      omega
  -- Peel up to 2 edges from c = 7 (into M5 and M4) so deg(7) <= 3!
  let c7 : Fin 8 := ⟨7, by omega⟩
  have hpeel7 : ∃ M5 M4 : Finset (Fin m × Fin 8),
      M5 ⊆ G1 ∧ M4 ⊆ G1 \ M5 ∧
      (∀ e ∈ M5, e.2 = c7) ∧ (∀ e ∈ M4, e.2 = c7) ∧
      M5.card ≤ 1 ∧ M4.card ≤ 1 ∧
      (((G1 \ M5) \ M4).filter fun e => e.2 = c7).card ≤ 3 := by
    let E7 := G1.filter fun e => e.2 = c7
    have hE7_le5 : E7.card ≤ 5 := (card_le_card (filter_subset_filter _ sdiff_subset)).trans hdC7
    by_cases hle3 : E7.card ≤ 3
    · exact ⟨∅, ∅, empty_subset _, empty_subset _, fun _ h => absurd h (notMem_empty _),
        fun _ h => absurd h (notMem_empty _), by simp, by simp, by simpa [E7] using hle3⟩
    · obtain ⟨e5, he5⟩ := card_pos.mp (by omega : 0 < E7.card)
      have he5G1 := (mem_filter.mp he5).1; have he5c7 := (mem_filter.mp he5).2
      by_cases hle4 : E7.card ≤ 4
      · refine ⟨{e5}, ∅, singleton_subset_iff.mpr he5G1, empty_subset _,
          fun e he => (mem_singleton.mp he) ▸ he5c7, fun _ h => absurd h (notMem_empty _), by simp, by simp, ?_⟩
        have hfeq : (((G1 \ {e5}) \ ∅).filter fun e => e.2 = c7) = E7.erase e5 := by
          ext e; simp only [sdiff_empty, mem_filter, mem_sdiff, mem_singleton, mem_erase, E7]; tauto
        rw [hfeq, card_erase_of_mem he5]; omega
      · obtain ⟨e4, he4⟩ := card_pos.mp (by rw [card_erase_of_mem he5]; omega : 0 < (E7.erase e5).card)
        have he4ne := (mem_erase.mp he4).1
        have he4G1 := (mem_filter.mp (mem_of_mem_erase he4)).1
        have he4c7 := (mem_filter.mp (mem_of_mem_erase he4)).2
        refine ⟨{e5}, {e4}, singleton_subset_iff.mpr he5G1,
          singleton_subset_iff.mpr (mem_sdiff.mpr ⟨he4G1, fun h => he4ne (mem_singleton.mp h)⟩),
          fun e he => (mem_singleton.mp he) ▸ he5c7, fun e he => (mem_singleton.mp he) ▸ he4c7,
          by simp, by simp, ?_⟩
        have hfeq : (((G1 \ {e5}) \ {e4}).filter fun e => e.2 = c7) = (E7.erase e5).erase e4 := by
          ext e; simp only [mem_filter, mem_sdiff, mem_singleton, mem_erase, E7]; tauto
        rw [hfeq, card_erase_of_mem he4, card_erase_of_mem he5]; omega
  obtain ⟨M5, M4, hM5sub, hM4sub, hM5c7, hM4c7, hM5le1, hM4le1, hG2_c7⟩ := hpeel7
  let G2 := (G1 \ M5) \ M4
  have hG2subG1 : G2 ⊆ G1 := sdiff_subset.trans sdiff_subset
  have hG2_W : ∀ i : Fin m, (G2.filter fun e => e.1 = i).card ≤ 2 := fun i =>
    (card_le_card (filter_subset_filter _ hG2subG1)).trans (hG1_W i)
  have hG2_C : ∀ c : Fin 8, (G2.filter fun e => e.2 = c).card ≤ 3 := fun c => by
    by_cases h7 : c.1 < 7
    · have h1 := hG1_C c h7
      have h2 := card_le_card (filter_subset_filter (fun e : Fin m × Fin 8 => e.2 = c) hG2subG1)
      have h3 := hw_ge3 c h7
      omega
    · have hc7 : c = c7 := Fin.ext (by dsimp only [c7]; have := c.2; omega)
      rw [hc7]; exact hG2_c7
  -- Extract matching M3 covering C3 = {c : Fin 8 | deg_G2(c) = 3} via Hall's theorem (3 > 2)!
  let C3 : Finset (Fin 8) := Finset.univ.filter fun c => (G2.filter fun e => e.2 = c).card = 3
  let avail3 (c : Fin 8) : Finset (Fin m) := (G2.filter fun e => e.2 = c).image Prod.fst
  have hHall3 : ∀ T : Finset ↑C3, T.card ≤ (T.biUnion fun c => avail3 c.1).card := fun T => by
    let T8 : Finset (Fin 8) := T.image Subtype.val
    let U : Finset (Fin m) := T.biUnion fun c => avail3 c.1
    have hTcard : T8.card = T.card := card_image_of_injOn fun _ _ _ _ h => Subtype.ext h
    have hE_eq1 : (G2.filter fun e => e.2 ∈ T8).card = 3 * T8.card := by
      have hbi : G2.filter (fun e => e.2 ∈ T8) = T8.biUnion fun c => G2.filter fun e => e.2 = c := by
        ext e; simp only [mem_filter, mem_biUnion]; exact ⟨fun ⟨h1, h2⟩ => ⟨e.2, h2, h1, rfl⟩, fun ⟨_, h2, h1, h3⟩ => ⟨h1, h3 ▸ h2⟩⟩
      have hpw : (T8 : Set (Fin 8)).PairwiseDisjoint fun c => G2.filter fun e => e.2 = c := fun a _ b _ hab =>
        disjoint_left.mpr fun e h1 h2 => hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hbi, card_biUnion hpw]
      calc ∑ c ∈ T8, (G2.filter fun e => e.2 = c).card
          = ∑ _c ∈ T8, 3 := sum_congr rfl fun c hc => by
              obtain ⟨c', _, rfl⟩ := mem_image.mp hc; exact (mem_filter.mp c'.2).2
        _ = 3 * T8.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hE_sub : G2.filter (fun e => e.2 ∈ T8) ⊆ U.biUnion fun i => G2.filter fun e => e.1 = i := fun e he => by
      obtain ⟨heG2, heT⟩ := mem_filter.mp he
      obtain ⟨c', hc'T, hc'eq⟩ := mem_image.mp heT
      refine mem_biUnion.mpr ⟨e.1, mem_biUnion.mpr ⟨c', hc'T, mem_image.mpr ⟨e, mem_filter.mpr ⟨heG2, hc'eq.symm⟩, rfl⟩⟩,
        mem_filter.mpr ⟨heG2, rfl⟩⟩
    have hE_le2 : (G2.filter fun e => e.2 ∈ T8).card ≤ 2 * U.card := by
      refine (card_le_card hE_sub).trans (card_biUnion_le.trans ?_)
      calc ∑ i ∈ U, (G2.filter fun e => e.1 = i).card
          ≤ ∑ _i ∈ U, 2 := sum_le_sum fun i _ => hG2_W i
        _ = 2 * U.card := by rw [sum_const, smul_eq_mul, mul_comm]
    dsimp only [U] at hE_le2
    omega
  obtain ⟨f3, hf3_inj, hf3_av⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑C3 => avail3 c.1)).mp hHall3
  let M3 : Finset (Fin m × Fin 8) := C3.attach.image fun c => (f3 c, c.1)
  have hM3sub : M3 ⊆ G2 := image_subset_iff.mpr fun c _ => by
    obtain ⟨e, he, hfe⟩ := mem_image.mp (hf3_av c)
    have h1 := (mem_filter.mp he).1; have h2 := (mem_filter.mp he).2
    have heq : (f3 c, c.1) = e := Prod.ext hfe.symm h2.symm
    exact heq ▸ h1
  have hM3match : ∀ e₁ ∈ M3, ∀ e₂ ∈ M3, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := fun e1 h1 e2 h2 hne => by
    obtain ⟨c1, _, rfl⟩ := mem_image.mp h1; obtain ⟨c2, _, rfl⟩ := mem_image.mp h2
    have hc12 : c1 ≠ c2 := fun h => hne (by rw [h])
    exact ⟨fun h => hc12 (hf3_inj h), fun h => hc12 (Subtype.ext h)⟩
  have hM3_w3 : ∀ e ∈ M3, w e.2 ≤ 3 := fun e he => by
    obtain ⟨c, _, rfl⟩ := mem_image.mp he
    by_cases h7 : c.1.1 < 7
    · have h1 := hG1_C c.1 h7
      have h2 : (G2.filter fun x => x.2 = c.1).card ≤ (G1.filter fun x => x.2 = c.1).card :=
        card_le_card (filter_subset_filter _ hG2subG1)
      have h3 := (mem_filter.mp c.2).2
      dsimp only; omega
    · have hc7 : c.1 = c7 := Fin.ext (by dsimp only [c7]; have := c.1.2; omega)
      rw [hc7, hw7]; omega
  let G3 := G2 \ M3
  have hG3_W : ∀ i : Fin m, (G3.filter fun e => e.1 = i).card ≤ 2 := fun i =>
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hG2_W i)
  have hG3_C : ∀ c : Fin 8, (G3.filter fun e => e.2 = c).card ≤ 2 := fun c => by
    by_cases h3 : (G2.filter fun e => e.2 = c).card = 3
    · have hcC3 : c ∈ C3 := mem_filter.mpr ⟨mem_univ _, h3⟩
      have hm : (f3 ⟨c, hcC3⟩, c) ∈ M3 := mem_image.mpr ⟨⟨c, hcC3⟩, mem_attach _ _, rfl⟩
      have hsub : (G3.filter fun e => e.2 = c) ⊆ (G2.filter fun e => e.2 = c).erase (f3 ⟨c, hcC3⟩, c) := fun e he =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp he).1).2 (h ▸ hm),
          mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩⟩
      have hmem : (f3 ⟨c, hcC3⟩, c) ∈ G2.filter fun e => e.2 = c := mem_filter.mpr ⟨hM3sub hm, rfl⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hmem, h3])
    · have := hG2_C c
      have h1 : (G3.filter fun e => e.2 = c).card ≤ (G2.filter fun e => e.2 = c).card :=
        card_le_card (filter_subset_filter _ sdiff_subset)
      omega
  obtain ⟨col2, hcol2_p, hcol2_c0⟩ := bipartite_edge_2color_deg_le2 G3 hG3_W hG3_C c0
  let M1 := G3.filter fun e => col2 e = false
  let M2 := G3.filter fun e => col2 e = true
  -- Define proper 6-coloring χ : Fin m × Fin 8 → ℕ with χ e ∈ {0, 1, 2, 3, 4, 5}!
  let chi (e : Fin m × Fin 8) : ℕ :=
    if e ∈ M0 then 0
    else if e ∈ M5 then 5
    else if e ∈ M4 then 4
    else if e ∈ M3 then 3
    else if col2 e = false then 1
    else 2
  have hchi_le : ∀ e ∈ G, chi e + w e.2 ≤ 6 := fun e he => by
    dsimp only [chi]
    by_cases h0 : e ∈ M0
    · rw [if_pos h0]
      by_cases hc : e.2 = c0; rw [hc]; omega; have := hw_le4 e.2 hc; omega
    · rw [if_neg h0]
      have heG1 : e ∈ G1 := mem_sdiff.mpr ⟨he, h0⟩
      by_cases h5 : e ∈ M5
      · rw [if_pos h5, hM5c7 e h5, hw7]; omega
      · rw [if_neg h5]
        by_cases h4 : e ∈ M4
        · rw [if_pos h4, hM4c7 e h4, hw7]; omega
        · rw [if_neg h4]
          have heG2 : e ∈ G2 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨heG1, h5⟩, h4⟩
          by_cases h3 : e ∈ M3
          · rw [if_pos h3]; have := hM3_w3 e h3; omega
          · rw [if_neg h3]
            have heG3 : e ∈ G3 := mem_sdiff.mpr ⟨heG2, h3⟩
            by_cases h1 : col2 e = false
            · rw [if_pos h1]
              by_cases hc : e.2 = c0; rw [hc]; omega; have := hw_le4 e.2 hc; omega
            · rw [if_neg h1]
              by_cases hc : e.2 = c0
              · by_cases hw5 : w c0 = 5
                · exfalso
                  have hc0_lt7 : c0.1 < 7 := by
                    by_contra hge
                    have heq : c0 = c7 := Fin.ext (by dsimp only [c7]; have := c0.2; omega)
                    rw [heq, hw7] at hw5; omega
                  have hc0_le1 : (G3.filter fun x => x.2 = c0).card ≤ 1 := by
                    have h1' := hG1_C c0 hc0_lt7
                    have h2' : (G3.filter fun x => x.2 = c0).card ≤ (G1.filter fun x => x.2 = c0).card :=
                      card_le_card (filter_subset_filter _ (sdiff_subset.trans hG2subG1))
                    omega
                  exact h1 (hcol2_c0 hc0_le1 e heG3 hc)
                · rw [hc]; omega
              · have := hw_le4 e.2 hc; omega
  have hchi_prop : ∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → chi e₁ ≠ chi e₂ := fun e1 h1 e2 h2 hne hadj => by
    dsimp only [chi]
    by_cases h10 : e1 ∈ M0 <;> by_cases h20 : e2 ∈ M0
    · exfalso; have hd := hM0match e1 h10 e2 h20 hne; rcases hadj with h | h; exact hd.1 h; exact hd.2 h
    · rw [if_pos h10, if_neg h20]; split_ifs <;> omega
    · rw [if_neg h10, if_pos h20]; split_ifs <;> omega
    · rw [if_neg h10, if_neg h20]
      have h1G1 : e1 ∈ G1 := mem_sdiff.mpr ⟨h1, h10⟩
      have h2G1 : e2 ∈ G1 := mem_sdiff.mpr ⟨h2, h20⟩
      by_cases h15 : e1 ∈ M5 <;> by_cases h25 : e2 ∈ M5
      · exact absurd (Finset.card_le_one.mp hM5le1 e1 h15 e2 h25) hne
      · rw [if_pos h15, if_neg h25]; split_ifs <;> omega
      · rw [if_neg h15, if_pos h25]; split_ifs <;> omega
      · rw [if_neg h15, if_neg h25]
        by_cases h14 : e1 ∈ M4 <;> by_cases h24 : e2 ∈ M4
        · exact absurd (Finset.card_le_one.mp hM4le1 e1 h14 e2 h24) hne
        · rw [if_pos h14, if_neg h24]; split_ifs <;> omega
        · rw [if_neg h14, if_pos h24]; split_ifs <;> omega
        · rw [if_neg h14, if_neg h24]
          have h1G2 : e1 ∈ G2 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1G1, h15⟩, h14⟩
          have h2G2 : e2 ∈ G2 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h2G1, h25⟩, h24⟩
          by_cases h13 : e1 ∈ M3 <;> by_cases h23 : e2 ∈ M3
          · exfalso; have hd := hM3match e1 h13 e2 h23 hne; rcases hadj with h | h; exact hd.1 h; exact hd.2 h
          · rw [if_pos h13, if_neg h23]; split_ifs <;> omega
          · rw [if_neg h13, if_pos h23]; split_ifs <;> omega
          · rw [if_neg h13, if_neg h23]
            have h1G3 : e1 ∈ G3 := mem_sdiff.mpr ⟨h1G2, h13⟩
            have h2G3 : e2 ∈ G3 := mem_sdiff.mpr ⟨h2G2, h23⟩
            have hne2 := hcol2_p e1 h1G3 e2 h2G3 hne hadj
            split_ifs with ha hb hb <;> simp_all
  have hchi_le5 : ∀ e : Fin m × Fin 8, chi e ≤ 5 := fun e => by
    dsimp only [chi]; split_ifs <;> omega
  have hchi_pos_eff1 : ∀ e ∈ G, eff e.1 = 1 → 1 ≤ chi e := fun e _ heff1 => by
    dsimp only [chi]
    have hn0 : e ∉ M0 := fun h0 => by have := hM0_eff0 e h0; omega
    rw [if_neg hn0]; split_ifs <;> omega
  -- Apply Galvin kernel lemma with ordW i c = 10 - chi (i, c) and ordC c i = chi (i, c)!
  let ordW : Fin m → Fin 8 → ℕ := fun i c => 10 - chi (i, c)
  let ordC : Fin 8 → Fin m → ℕ := fun c i => chi (i, c)
  refine bipartite_list_edge_color_of_kernel G L ordW ordC ?_ ?_ ?_
  · intro i c1 c2 h1 h2 hne heq
    have hne_c := hchi_prop (i, c1) h1 (i, c2) h2 (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl)
    have hle1 := hchi_le5 (i, c1); have hle2 := hchi_le5 (i, c2)
    dsimp only [ordW] at heq; omega
  · intro c i1 i2 h1 h2 hne heq
    exact hchi_prop (i1, c) h1 (i2, c) h2 (fun h => hne (congrArg Prod.fst h)) (Or.inr rfl) heq
  · intro e he
    have hchi_bd := hchi_le e he
    have hchi_le5_e := hchi_le5 e
    have hLbd := hL e he
    -- outW <= chi e (via image chi into range (chi e))
    let SW := G.filter fun e' => e'.1 = e.1 ∧ ordW e.1 e'.2 > ordW e.1 e.2
    let SC := G.filter fun e' => e'.2 = e.2 ∧ ordC e.2 e'.1 > ordC e.2 e.1
    have hSW_le_chi : SW.card ≤ chi e := by
      have hinj : Set.InjOn chi (SW : Set (Fin m × Fin 8)) := fun a ha b hb heq => by
        by_contra hne
        exact hchi_prop a (mem_filter.mp (mem_coe.mp ha)).1 b (mem_filter.mp (mem_coe.mp hb)).1 hne
          (Or.inl ((mem_filter.mp (mem_coe.mp ha)).2.1.trans (mem_filter.mp (mem_coe.mp hb)).2.1.symm)) heq
      have hsub : SW.image chi ⊆ Finset.range (chi e) := image_subset_iff.mpr fun e' he' => by
        have hgt := (mem_filter.mp he').2.2
        have h1eq := (mem_filter.mp he').2.1
        dsimp only [ordW] at hgt
        have hle1 := hchi_le5 (e.1, e'.2); have hle2 := hchi_le5 (e.1, e.2)
        have hpair1 : (e.1, e'.2) = e' := Prod.ext h1eq.symm rfl
        have hpair2 : (e.1, e.2) = e := Prod.ext rfl rfl
        rw [hpair1] at hgt hle1; rw [hpair2] at hgt hle2
        exact mem_range.mpr (by omega)
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans (by rw [card_range])
    have hSC_le : SC.card ≤ min 5 (6 - w e.2) - chi e := by
      have hinj : Set.InjOn chi (SC : Set (Fin m × Fin 8)) := fun a ha b hb heq => by
        by_contra hne
        exact hchi_prop a (mem_filter.mp (mem_coe.mp ha)).1 b (mem_filter.mp (mem_coe.mp hb)).1 hne
          (Or.inr ((mem_filter.mp (mem_coe.mp ha)).2.1.trans (mem_filter.mp (mem_coe.mp hb)).2.1.symm)) heq
      have hsub : SC.image chi ⊆ Finset.Ioc (chi e) (min 5 (6 - w e.2)) := image_subset_iff.mpr fun e' he' => by
        have he'G := (mem_filter.mp he').1
        have h2eq := (mem_filter.mp he').2.1
        have hgt := (mem_filter.mp he').2.2
        dsimp only [ordC] at hgt
        have hpair1 : (e'.1, e.2) = e' := Prod.ext rfl h2eq.symm
        have hpair2 : (e.1, e.2) = e := Prod.ext rfl rfl
        rw [hpair1, hpair2] at hgt
        have hbd' := hchi_le e' he'G
        have hle5' := hchi_le5 e'
        rw [h2eq] at hbd'
        exact mem_Ioc.mpr ⟨hgt, by omega⟩
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans (by rw [Nat.card_Ioc])
    by_cases heff0 : eff e.1 = 0
    · change SW.card + SC.card < (L e).card
      omega
    · have heff1 : eff e.1 = 1 := by have := heff e.1; omega
      have hchi_ge1 : 1 ≤ chi e := hchi_pos_eff1 e he heff1
      by_cases hchi1 : chi e = 1
      · have hSW0 : SW.card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro e' he'
          have he'G := (mem_filter.mp he').1
          have h1eq := (mem_filter.mp he').2.1
          have hgt := (mem_filter.mp he').2.2
          dsimp only [ordW] at hgt
          have hpair1 : (e.1, e'.2) = e' := Prod.ext h1eq.symm rfl
          have hpair2 : (e.1, e.2) = e := Prod.ext rfl rfl
          rw [hpair1, hpair2] at hgt
          have hge1' := hchi_pos_eff1 e' he'G (h1eq ▸ heff1)
          have hle1 := hchi_le5 e'
          omega
        change SW.card + SC.card < (L e).card
        omega
      · have hSW_le1 : SW.card ≤ 1 := by
          have hsub : SW ⊆ (G.filter fun e' => e'.1 = e.1).erase e := fun e' he' => by
            have hne : e' ≠ e := fun h => by
              have hgt := (mem_filter.mp he').2.2
              rw [h] at hgt; exact lt_irrefl _ hgt
            exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨(mem_filter.mp he').1, (mem_filter.mp he').2.1⟩⟩
          have hd := hdW e.1
          have hmem : e ∈ G.filter fun e' => e'.1 = e.1 := mem_filter.mpr ⟨he, rfl⟩
          have h1 := (card_le_card hsub).trans (le_of_eq (card_erase_of_mem hmem))
          omega
        change SW.card + SC.card < (L e).card
        omega

/-- Helper: extract consecutive edge from `List.IsChain`. -/
private lemma isChain_getElem {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.IsChain R) (k : ℕ) (hk : k + 1 < l.length) :
    R (l[k]'(by omega)) (l[k + 1]'hk) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    cases tl with
    | nil => simp at hk
    | cons b tl2 =>
      rw [List.isChain_cons_cons] at h
      cases k with
      | zero => exact h.1
      | succ k' => exact ih h.2 k' (by simpa using hk)

set_option maxHeartbeats 2400000 in
/-- In a Fano `K_7` (`C` has 7 blocks, each `v ∈ F` lies in 3 blocks of `C`, any 2 points of `F` lie in a unique block of `C`),
for any 2 distinct points `f₁, f₂ ∈ F`, at most 2 colors `c : Fin 8` with `c.1 < 7` have `S c` disjoint from `{f₁, f₂}`. -/
lemma k8_fano_avoid2_le2 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (f₁ f₂ : Fin 13)
    (hf1 : f₁ ∈ Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)
    (hf2 : f₂ ∈ Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)
    (hf12 : f₁ ≠ f₂) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let c8 : ↑L3 → Fin 8 := fun A => Fin.castSucc (c3 A)
    let S (c : Fin 8) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c8 ⟨b, hb⟩ = c).biUnion id
    (Finset.univ.filter fun c : Fin 8 => c.1 < 7 ∧ f₁ ∉ S c ∧ f₂ ∉ S c).card ≤ 2 := by
  intro L3 c8 S
  have hCL_L : C ⊆ L := hCL.trans (filter_subset _ _)
  let C1 := C.filter fun B => f₁ ∈ B
  let C2 := C.filter fun B => f₂ ∈ B
  have hC1_3 : C1.card = 3 := (mem_filter.mp hf1).2
  have hC2_3 : C2.card = 3 := (mem_filter.mp hf2).2
  have hpair := (fano_pair_covered_by_C L hlin C hCL hF7 hBF3).1 f₁ hf1 f₂ hf2 hf12
  obtain ⟨B0, hB0C, hf1B0, hf2B0⟩ := hpair
  have hinter1 : (C1 ∩ C2).card = 1 := by
    have heq : C1 ∩ C2 = {B0} := eq_singleton_iff_unique_mem.mpr
      ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨hB0C, hf1B0⟩, mem_filter.mpr ⟨hB0C, hf2B0⟩⟩, fun B hB => by
        by_contra hne
        have hBC := (mem_filter.mp (mem_inter.mp hB).1).1
        have hf1B := (mem_filter.mp (mem_inter.mp hB).1).2
        have hf2B := (mem_filter.mp (mem_inter.mp hB).2).2
        have hsub : ({f₁, f₂} : Block13) ⊆ B ∩ B0 :=
          insert_subset (mem_inter.mpr ⟨hf1B, hf1B0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hf2B, hf2B0⟩))
        have hle := (card_le_card hsub).trans (hlin B (hCL_L hBC) B0 (hCL_L hB0C) hne)
        rw [card_pair hf12] at hle; omega⟩
    rw [heq, card_singleton]
  have hun5 : (C1 ∪ C2).card = 5 := by
    have h := card_union_add_card_inter C1 C2; omega
  have hC_int : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty := fun A hA B hB hne => by
    by_contra hno; rw [not_nonempty_iff_eq_empty] at hno
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hBF3 A hA]; omega : 0 < (A ∩ F).card)
    have hxA := (mem_inter.mp hx).1; have hxF := (mem_inter.mp hx).2
    have hxnB : x ∉ B := fun h => notMem_empty x (hno ▸ mem_inter.mpr ⟨hxA, h⟩)
    let Cx := (C.filter fun D => x ∈ D).erase A
    have hCx2 : Cx.card = 2 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hA, hxA⟩), (mem_filter.mp hxF).2]
    have hcovB : B ∩ F ⊆ Cx.biUnion fun D => D ∩ B := fun y hy => by
      have hyB := (mem_inter.mp hy).1; have hyF := (mem_inter.mp hy).2
      have hxy : x ≠ y := fun h => hxnB (h ▸ hyB)
      obtain ⟨D, hDC, hxD, hyD⟩ := (fano_pair_covered_by_C L hlin C hCL hF7 hBF3).1 x hxF y hyF hxy
      have hDA : D ≠ A := fun h => notMem_empty y (hno ▸ mem_inter.mpr ⟨h ▸ hyD, hyB⟩)
      exact mem_biUnion.mpr ⟨D, mem_erase.mpr ⟨hDA, mem_filter.mpr ⟨hDC, hxD⟩⟩, mem_inter.mpr ⟨hyD, hyB⟩⟩
    have hle2 : (B ∩ F).card ≤ 2 := by
      refine (card_le_card hcovB).trans (card_biUnion_le.trans ?_)
      calc ∑ D ∈ Cx, (D ∩ B).card ≤ ∑ _D ∈ Cx, 1 := sum_le_sum fun D hD => by
            have hDC := (mem_filter.mp (mem_of_mem_erase hD)).1
            have hDB : D ≠ B := fun h => hxnB (h ▸ (mem_filter.mp (mem_of_mem_erase hD)).2)
            exact hlin D (hCL_L hDC) B (hCL_L hB) hDB
        _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hCx2]
    have h3 : (B ∩ F).card = 3 := hBF3 B hB; omega
  let Hit : Finset (Fin 8) := (C1 ∪ C2).attach.image fun B => c8 ⟨B.1, hCL (by
    rcases mem_union.mp B.2 with h | h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1)⟩
  have hHit5 : Hit.card = 5 := by
    have hinj : Set.InjOn (fun B : ↑(C1 ∪ C2) => c8 ⟨B.1, hCL (by
        rcases mem_union.mp B.2 with h | h; exact (mem_filter.mp h).1; exact (mem_filter.mp h).1)⟩)
        ((C1 ∪ C2).attach : Set _) := fun A _ B _ heq => by
      by_contra hne
      have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
      have hAC : A.1 ∈ C := by rcases mem_union.mp A.2 with h | h; exact (mem_filter.mp h).1; exact (mem_filter.mp h).1
      have hBC : B.1 ∈ C := by rcases mem_union.mp B.2 with h | h; exact (mem_filter.mp h).1; exact (mem_filter.mp h).1
      exact hc3_prop _ _ (fun h => hAB (Subtype.mk.inj h)) (hC_int A.1 hAC B.1 hBC hAB) (Fin.castSucc_injective 7 heq)
    dsimp only [Hit]
    rw [card_image_of_injOn hinj, card_attach, hun5]
  have hHit_sub : Hit ⊆ Finset.univ.filter fun c : Fin 8 => c.1 < 7 := image_subset_iff.mpr fun B _ =>
    mem_filter.mpr ⟨mem_univ _, (c3 _).2⟩
  have hdj : Disjoint (Finset.univ.filter fun c : Fin 8 => c.1 < 7 ∧ f₁ ∉ S c ∧ f₂ ∉ S c) Hit :=
    disjoint_left.mpr fun c hc hH => by
      obtain ⟨B, _, rfl⟩ := mem_image.mp hH
      have hBL3 : B.1 ∈ L3 := hCL (by rcases mem_union.mp B.2 with h | h; exact (mem_filter.mp h).1; exact (mem_filter.mp h).1)
      have hBS : B.1 ⊆ S (c8 ⟨B.1, hBL3⟩) := fun x hx =>
        mem_biUnion.mpr ⟨B.1, mem_filter.mpr ⟨hBL3, hBL3, rfl⟩, hx⟩
      rcases mem_union.mp B.2 with h1 | h2
      · exact (mem_filter.mp hc).2.2.1 (hBS (mem_filter.mp h1).2)
      · exact (mem_filter.mp hc).2.2.2 (hBS (mem_filter.mp h2).2)
  have hun_sub : (Finset.univ.filter fun c : Fin 8 => c.1 < 7 ∧ f₁ ∉ S c ∧ f₂ ∉ S c) ∪ Hit ⊆
      Finset.univ.filter fun c : Fin 8 => c.1 < 7 :=
    union_subset (fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2.1⟩) hHit_sub
  have h7 : (Finset.univ.filter fun c : Fin 8 => c.1 < 7).card = 7 := by decide
  have hle := card_le_card hun_sub
  rw [card_union_of_disjoint hdj, hHit5, h7] at hle
  omega

/-- Pure linear aggregate-count arithmetic lemma for `k_4 = 1` proving all 5 `k = 8` `hcut` bounds. -/
lemma k8_hcut_arith_k4_1
    (a0 a1 a2 in_s sc d4_min eF_av r sumR : ℕ)
    (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    (ha_pos : 1 ≤ a0 + a1 + a2)
    (ha_le : a0 + a1 + a2 ≤ 5)
    (hin_s : in_s ≤ 1)
    (hins0 : in_s = 0 → a0 + a1 + a2 < 5)
    (hsc : sc ≤ 1)
    (hsc0 : in_s = 1 → sc = 0 → 1 ≤ a0)
    (hsc1 : in_s = 1 → sc = 1 → 1 ≤ a1)
    (hd4 : (if 2 + (1 - in_s) ≤ (5 - (a0 + a1 + a2)) then 0 else 2 + (1 - in_s) - (5 - (a0 + a1 + a2))) ≤ d4_min)
    (hr1_sl : r = 1 → a1 + in_s + d4_min = 0)
    (hr2_s1 : r ≤ 2 → in_s = 1 → sc = 1 → False)
    (heF_av : eF_av ≤ (if a0 + a1 + a2 = 5 then 0 else if a0 + a1 + a2 = 4 then 1 else if a0 + a1 + a2 = 3 then 3 else 6))
    (hf1 : sumR ≤ 3 * r + eF_av + (a0 + a1 + a2) * r - (a1 + in_s + d4_min))
    (hf2 : sumR ≤ 3 * r +
        min 6 (min r (a1 + 2 * a2 + 5 * (5 - (a0 + a1 + a2)))) +
        min ((a0 - (if in_s = 1 ∧ sc = 0 then 1 else 0)) * min 3 r +
             (if in_s = 1 ∧ sc = 0 then min 2 (r - 1) else 0) +
             (a1 - (if in_s = 1 ∧ sc = 1 then 1 else 0)) * min 2 (r - 1) +
             (if in_s = 1 ∧ sc = 1 then min 1 (r - 2) else 0) + a2)
            ((a0 + a1 + a2) * r - (a1 + in_s + d4_min))) :
    sumR ≤ 7 * r ∧
    sumR < 6 * r + max 2 (a0 + 1) ∧
    (a0 = 0 → 6 * r + 1 ≤ sumR → False) ∧
    sumR ≤ 6 * r + 3 ∧
    (6 * r + 3 ≤ sumR → a1 = 0) := by
  have hsum_le : sumR ≤ k8_bd_k4_1 a0 a1 a2 in_s sc r := by
    dsimp only [k8_bd_k4_1]
    exact le_min (by omega) (by omega)
  have hok := k8_ok_k4_1_of_le a0 a1 a2 in_s sc r ha_le hin_s hsc hr7
  dsimp only [k8_ok_k4_1] at hok
  have hval : ((1 ≤ r) && (r ≤ 7) && (1 ≤ a0 + a1 + a2) && (a0 + a1 + a2 ≤ 5) && (in_s ≤ 1) && (sc ≤ 1) &&
      (in_s != 0 || a0 + a1 + a2 < 5) &&
      (!(in_s == 1 && sc == 0) || 1 ≤ a0) &&
      (!(in_s == 1 && sc == 1) || 1 ≤ a1) &&
      (r != 1 || a1 + in_s + (if 2 + (1 - in_s) ≤ 5 - (a0 + a1 + a2) then 0 else 2 + (1 - in_s) - (5 - (a0 + a1 + a2))) == 0) &&
      (!(r ≤ 2 && in_s == 1 && sc == 1))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, beq_eq_false_iff_ne,
      decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr1, hr7⟩, ha_pos⟩, ha_le⟩, hin_s⟩, hsc⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases h : in_s = 0; right; exact hins0 h; left; exact h
    · by_cases h1 : in_s = 1; by_cases h2 : sc = 0; right; exact hsc0 h1 h2; left; right; exact h2; left; left; exact h1
    · by_cases h1 : in_s = 1; by_cases h2 : sc = 1; right; exact hsc1 h1 h2; left; right; exact h2; left; left; exact h1
    · by_cases h1 : r = 1; right; have := hr1_sl h1; omega; left; exact h1
    · by_cases h1 : r ≤ 2; by_cases h2 : in_s = 1; right; exact fun h3 => hr2_s1 h1 h2 h3; left; right; exact h2; left; left; exact h1
  rw [hval, Bool.not_true, if_neg (by decide)] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨by omega, by omega, fun ha0 hge => ?_, by omega, fun hge => ?_⟩
  · rcases h3 with hne | hlt; exact absurd ha0 hne; omega
  · rcases h5 with hlt | ha1; omega; exact ha1

/-- Pure linear aggregate-count arithmetic lemma for `k_4 = 2` proving all 5 `k = 8` `hcut` bounds. -/
lemma k8_hcut_arith_k4_2
    (hf : Bool)
    (a0 a1 a2 in_s sc eF_av r sumR : ℕ)
    (hr1 : 1 ≤ r) (hr7 : r ≤ 7)
    (ha_pos : 1 ≤ a0 + a1 + a2)
    (ha_le : a0 + a1 + a2 ≤ 4)
    (hin_s : in_s ≤ 1)
    (hins0 : in_s = 0 → a0 + a1 + a2 < 4)
    (hsc : sc ≤ 1)
    (hsc0 : in_s = 1 → sc = 0 → 1 ≤ a0)
    (hsc1 : in_s = 1 → sc = 1 → 1 ≤ a1)
    (hsmin2 : in_s = 1 → sc = 1 → a0 = 0)
    (hr1_sl : r = 1 → a1 + in_s = 0)
    (hr2_s1 : r ≤ 2 → in_s = 1 → sc = 1 → False)
    (heF_av : eF_av ≤ (if a0 + a1 + a2 = 4 then 1 else if a0 + a1 + a2 = 3 then 3 else 6))
    (hf1 : sumR ≤ 3 * r + eF_av + (a0 + a1 + a2) * r - (a1 + in_s))
    (hf2 : sumR ≤ 3 * r +
        min 6 (min (r + (if hf = true ∧ ¬ (r = 1 ∧ 3 ≤ a0 + a1 + a2) then 1 else 0))
          (a1 + 2 * a2 + 5 * ((4 - (a0 + a1 + a2)) -
            (if 1 ≤ a0 ∧ in_s = 0 then 1 else 0)) + 1)) +
        min ((a0 - (if in_s = 1 ∧ sc = 0 then 1 else 0)) * min 3 r +
             (if in_s = 1 ∧ sc = 0 then min 2 (r - 1) else 0) +
             (a1 - (if in_s = 1 ∧ sc = 1 then 1 else 0)) * min 2 (r - 1) +
             (if in_s = 1 ∧ sc = 1 then min 1 (r - 2) else 0) + a2)
            ((a0 + a1 + a2) * r - (a1 + in_s))) :
    sumR ≤ 7 * r ∧
    sumR < 6 * r + max 2 (a0 + 1) ∧
    (a0 = 0 → 6 * r + 1 ≤ sumR → r = 1 ∧ a1 = 0 ∧ in_s = 0) ∧
    sumR ≤ 6 * r + 3 ∧
    (6 * r + 3 ≤ sumR → a1 = 0) := by
  have hsum_le : sumR ≤ k8_bd_k4_2 hf a0 a1 a2 in_s sc r := by
    dsimp only [k8_bd_k4_2]
    exact le_min (by omega) (by omega)
  have hok := k8_ok_k4_2_of_le hf a0 a1 a2 in_s sc r ha_le hin_s hsc hr7
  dsimp only [k8_ok_k4_2] at hok
  have hval : ((1 ≤ r) && (r ≤ 7) && (1 ≤ a0 + a1 + a2) && (a0 + a1 + a2 ≤ 4) && (in_s ≤ 1) && (sc ≤ 1) &&
      (in_s != 0 || a0 + a1 + a2 < 4) &&
      (!(in_s == 1 && sc == 0) || 1 ≤ a0) &&
      (!(in_s == 1 && sc == 1) || 1 ≤ a1) &&
      (!(in_s == 1 && sc == 1) || a0 == 0) &&
      (r != 1 || a1 + in_s == 0) &&
      (!(r ≤ 2 && in_s == 1 && sc == 1))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, beq_eq_false_iff_ne,
      decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr1, hr7⟩, ha_pos⟩, ha_le⟩, hin_s⟩, hsc⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases h : in_s = 0; right; exact hins0 h; left; exact h
    · by_cases h1 : in_s = 1; by_cases h2 : sc = 0; right; exact hsc0 h1 h2; left; right; exact h2; left; left; exact h1
    · by_cases h1 : in_s = 1; by_cases h2 : sc = 1; right; exact hsc1 h1 h2; left; right; exact h2; left; left; exact h1
    · by_cases h1 : in_s = 1; by_cases h2 : sc = 1; right; exact hsmin2 h1 h2; left; right; exact h2; left; left; exact h1
    · by_cases h1 : r = 1; right; exact hr1_sl h1; left; exact h1
    · by_cases h1 : r ≤ 2; by_cases h2 : in_s = 1; right; exact fun h3 => hr2_s1 h1 h2 h3; left; right; exact h2; left; left; exact h1
  rw [hval, Bool.not_true, if_neg (by decide)] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨by omega, by omega, fun ha0 hge => ?_, by omega, fun hge => ?_⟩
  · rcases h3 with (hne | hlt) | ⟨⟨hr1', ha1'⟩, hins'⟩
    · exact absurd ha0 hne
    · omega
    · exact ⟨hr1', ha1', hins'⟩
  · rcases h5 with hlt | ha1; omega; exact ha1

set_option maxHeartbeats 2400000 in
/-- Alternating-tree lemma for a matching `M ⊆ G` of `C7 → W0` with `M.card < C7.card`:
if `M` is maximum (no larger matching of `C7 → W0` exists inside `G`), then the set `T ⊆ C7`
of colors reachable from `C7 \ M.image Prod.snd` by `M`-alternating paths satisfies:
1. `T.Nonempty` and `T ⊆ C7`,
2. every `u ∈ W0` adjacent in `G` to some `c ∈ T` is matched in `M` to a color in `T` (so `|N_G(T) ∩ W0| < |T|`),
3. for every `c0 ∈ T`, there exists a matching `M' ⊆ G` of `C7 → W0` with `M'.card = M.card`,
   `M'.image Prod.fst = M.image Prod.fst`, and `c0 ∉ M'.image Prod.snd`. -/
lemma k8_alternating_tree {m : ℕ}
    (G : Finset (Fin m × Fin 8))
    (W0 : Finset (Fin m)) (C7 : Finset (Fin 8))
    (M : Finset (Fin m × Fin 8))
    (hMsub : M ⊆ G)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hMW0 : ∀ e ∈ M, e.1 ∈ W0) (hMC7 : ∀ e ∈ M, e.2 ∈ C7)
    (hMmax : ∀ M' : Finset (Fin m × Fin 8), M' ⊆ G →
      (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) →
      (∀ e ∈ M', e.1 ∈ W0) → (∀ e ∈ M', e.2 ∈ C7) → M'.card ≤ M.card)
    (hlt : M.card < C7.card) :
    ∃ T : Finset (Fin 8),
      T.Nonempty ∧ T ⊆ C7 ∧ (∃ cu ∈ T, cu ∉ M.image Prod.snd) ∧
      (∀ c ∈ T, ∀ u ∈ W0, (u, c) ∈ G → ∃ c' ∈ T, (u, c') ∈ M) ∧
      (∀ c0 ∈ T, ∃ M' : Finset (Fin m × Fin 8),
        M' ⊆ G ∧
        (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
        (∀ e ∈ M', e.1 ∈ W0) ∧ (∀ e ∈ M', e.2 ∈ C7) ∧
        M'.card = M.card ∧ M'.image Prod.fst = M.image Prod.fst ∧
        c0 ∉ M'.image Prod.snd) := by
  let Unm : Finset (Fin 8) := C7 \ M.image Prod.snd
  have hUnm_ne : Unm.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    have := (card_le_card hemp).trans card_image_le; omega
  let Step (c c' : Fin 8) : Prop := c ∈ C7 ∧ c' ∈ C7 ∧ ∃ u ∈ W0, (u, c) ∈ G ∧ (u, c') ∈ M
  let Reach (c' : Fin 8) : Prop := ∃ c0 ∈ Unm, Relation.ReflTransGen Step c0 c'
  let T : Finset (Fin 8) := C7.filter fun c => Reach c
  have hTsub : T ⊆ C7 := filter_subset _ _
  have hUnm_sub : Unm ⊆ T := fun c hc =>
    mem_filter.mpr ⟨(mem_sdiff.mp hc).1, c, hc, Relation.ReflTransGen.refl⟩
  have hTne : T.Nonempty := hUnm_ne.mono hUnm_sub
  have hSwap : ∀ n : ℕ, ∀ l : List (Fin 8), l.length = n → ∀ c0 c : Fin 8,
      c0 ∈ Unm → l.head? = some c0 → l.getLast? = some c → l.IsChain Step →
      ∃ M' : Finset (Fin m × Fin 8),
        M' ⊆ G ∧
        (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
        (∀ e ∈ M', e.1 ∈ W0) ∧ (∀ e ∈ M', e.2 ∈ C7) ∧
        M'.card = M.card ∧ M'.image Prod.fst = M.image Prod.fst ∧
        c ∉ M'.image Prod.snd ∧
        (∀ e ∈ M, e.2 ∉ l → e ∈ M') := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hlen c0 c hc0U hhead hlast hchain
      cases l with
      | nil => simp at hhead
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases tl with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          exact ⟨M, hMsub, hMm, hMW0, hMC7, rfl, rfl, (mem_sdiff.mp hc0U).2, fun _ h _ => h⟩
        | cons b tl2 =>
          have hne_l : (a :: b :: tl2) ≠ [] := List.cons_ne_nil _ _
          have hlast_val : (a :: b :: tl2).getLast hne_l = c := by
            rw [List.getLast?_eq_getLast_of_ne_nil hne_l] at hlast
            exact Option.some.inj hlast
          let pref := (a :: b :: tl2).dropLast
          have hpref_ne : pref ≠ [] := by simp [pref]
          have heq_l : pref ++ [c] = a :: b :: tl2 := by
            rw [← hlast_val]; exact List.dropLast_append_getLast hne_l
          let prev := pref.getLast hpref_ne
          have hpref_len : pref.length < n := by
            have := congrArg List.length heq_l
            simp only [List.length_append, List.length_singleton] at this; omega
          have hpref_head : pref.head? = some a := by
            have := congrArg List.head? heq_l
            rw [List.head?_append_of_ne_nil _ hpref_ne] at this; simpa using this
          have hpref_last : pref.getLast? = some prev :=
            List.getLast?_eq_getLast_of_ne_nil hpref_ne
          have hchain_app : (pref ++ [c]).IsChain Step := heq_l ▸ hchain
          have hpref_chain : pref.IsChain Step := (List.isChain_append.mp hchain_app).1
          have hstep_last : Step prev c :=
            (List.isChain_append.mp hchain_app).2.2 prev (List.getLast?_eq_getLast_of_ne_nil hpref_ne) c rfl
          by_cases hc_in : c ∈ pref
          · obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hc_in
            let p1 := l1 ++ [c]
            have hp1_lt : p1.length < n := by
              have h1 := congrArg List.length hsplit
              simp only [List.length_append, List.length_cons] at h1
              have : p1.length = l1.length + 1 := by simp [p1]
              omega
            have hp1_head : p1.head? = some a := by
              have hne1 : p1 ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              have h1 : pref = p1 ++ l2 := by rw [hsplit]; simp [p1]
              have h2 := congrArg List.head? h1
              rw [List.head?_append_of_ne_nil _ hne1, hpref_head] at h2; exact h2.symm
            have hp1_last : p1.getLast? = some c := by simp [p1]
            have hp1_chain : p1.IsChain Step := by
              have h1 : pref = p1 ++ l2 := by rw [hsplit]; simp [p1]
              exact (List.isChain_append.mp (h1 ▸ hpref_chain)).1
            obtain ⟨M', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih p1.length hp1_lt p1 rfl a c hc0U hp1_head hp1_last hp1_chain
            refine ⟨M', h1, h2, h3, h4, h5, h6, h7, fun e heM henl => h8 e heM fun hmem => henl ?_⟩
            rw [← heq_l]; refine List.mem_append_left _ ?_
            rw [hsplit]; simp only [p1, List.mem_append, List.mem_cons] at hmem ⊢; tauto
          · obtain ⟨hprevC7, hcC7, u, huW0, huprevG, hucM⟩ := hstep_last
            obtain ⟨M1, hM1sub, hM1m, hM1W0, hM1C7, hM1c, hM1fst, hprev_unm, hM1pres⟩ :=
              ih pref.length hpref_len pref rfl a prev hc0U hpref_head hpref_last hpref_chain
            have hucM1 : (u, c) ∈ M1 := hM1pres (u, c) hucM hc_in
            have hprev_ne_c : prev ≠ c := fun h => hc_in (h ▸ List.getLast_mem hpref_ne)
            have huprev_nM1 : (u, prev) ∉ M1 := fun h => hprev_unm (mem_image.mpr ⟨(u, prev), h, rfl⟩)
            let M' := insert (u, prev) (M1.erase (u, c))
            refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro e he; rcases mem_insert.mp he with rfl | he'
              · exact huprevG
              · exact hM1sub (mem_of_mem_erase he')
            · intro e1 h1 e2 h2 hne
              rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
              · exact absurd rfl hne
              · refine ⟨fun h => (hM1m (u, c) hucM1 e2 (mem_of_mem_erase h2') (mem_erase.mp h2').1.symm).1 h,
                  fun h => hprev_unm (mem_image.mpr ⟨e2, mem_of_mem_erase h2', h.symm⟩)⟩
              · refine ⟨fun h => (hM1m e1 (mem_of_mem_erase h1') (u, c) hucM1 (mem_erase.mp h1').1).1 h,
                  fun h => hprev_unm (mem_image.mpr ⟨e1, mem_of_mem_erase h1', h⟩)⟩
              · exact hM1m e1 (mem_of_mem_erase h1') e2 (mem_of_mem_erase h2') hne
            · intro e he; rcases mem_insert.mp he with rfl | he'
              · exact huW0
              · exact hM1W0 e (mem_of_mem_erase he')
            · intro e he; rcases mem_insert.mp he with rfl | he'
              · exact hprevC7
              · exact hM1C7 e (mem_of_mem_erase he')
            · rw [card_insert_of_notMem (fun h => huprev_nM1 (mem_of_mem_erase h)), card_erase_of_mem hucM1, hM1c]
              have : 1 ≤ M.card := card_pos.mpr ⟨(u, c), hucM⟩; omega
            · rw [← hM1fst]; ext v; simp only [M', mem_image, mem_insert, mem_erase]
              constructor
              · rintro ⟨e, rfl | ⟨_, he1⟩, rfl⟩
                · exact ⟨(u, c), hucM1, rfl⟩
                · exact ⟨e, he1, rfl⟩
              · rintro ⟨e, he1, rfl⟩
                by_cases heq : e = (u, c)
                · exact ⟨(u, prev), Or.inl rfl, by rw [heq]⟩
                · exact ⟨e, Or.inr ⟨heq, he1⟩, rfl⟩
            · intro hcm; obtain ⟨e, heM', hec⟩ := mem_image.mp hcm
              rcases mem_insert.mp heM' with rfl | he'
              · exact hprev_ne_c hec
              · exact (hM1m e (mem_of_mem_erase he') (u, c) hucM1 (mem_erase.mp he').1).2 hec
            · intro e heM henl
              have henpref : e.2 ∉ pref := fun h => henl (heq_l ▸ List.mem_append_left _ h)
              have heM1 : e ∈ M1 := hM1pres e heM henpref
              have hene : e ≠ (u, c) := fun h => henl (heq_l ▸ List.mem_append_right _ (by rw [h]; simp))
              exact mem_insert_of_mem (mem_erase.mpr ⟨hene, heM1⟩)
  have hRTG_to_list : ∀ c0 c : Fin 8, Relation.ReflTransGen Step c0 c →
      ∃ l : List (Fin 8), l.head? = some c0 ∧ l.getLast? = some c ∧ l.IsChain Step := fun c0 c hrt => by
    induction hrt with
    | refl => exact ⟨[c0], rfl, rfl, List.isChain_singleton c0⟩
    | @tail b d _ hstep ih =>
      obtain ⟨l, hh, hl, hc⟩ := ih
      have hlne : l ≠ [] := fun h => by rw [h] at hh; simp at hh
      refine ⟨l ++ [d], by rw [List.head?_append_of_ne_nil _ hlne]; exact hh, by simp,
        List.isChain_append.mpr ⟨hc, List.isChain_singleton d, fun x hx y hy => ?_⟩⟩
      rw [hl] at hx; rw [← Option.mem_some_iff.mp hx]
      rw [← Option.mem_some_iff.mp (by simpa using hy : y ∈ some d)]
      exact hstep
  have hSwap_T : ∀ c0 ∈ T, ∃ M' : Finset (Fin m × Fin 8),
      M' ⊆ G ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ e ∈ M', e.1 ∈ W0) ∧ (∀ e ∈ M', e.2 ∈ C7) ∧
      M'.card = M.card ∧ M'.image Prod.fst = M.image Prod.fst ∧ c0 ∉ M'.image Prod.snd := fun c hcT => by
    obtain ⟨c0, hc0U, hrt⟩ := (mem_filter.mp hcT).2
    obtain ⟨l, hh, hl, hch⟩ := hRTG_to_list c0 c hrt
    obtain ⟨M', h1, h2, h3, h4, h5, h6, h7, _⟩ := hSwap l.length l rfl c0 c hc0U hh hl hch
    exact ⟨M', h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨T, hTne, hTsub, (by obtain ⟨cu, hcu⟩ := hUnm_ne; exact ⟨cu, hUnm_sub hcu, (mem_sdiff.mp hcu).2⟩), fun c hcT u huW0 hucG => ?_, hSwap_T⟩
  obtain ⟨M', hM'sub, hM'm, hM'W0, hM'C7, hM'c, hM'fst, hc_unm⟩ := hSwap_T c hcT
  have hu_matched : u ∈ M.image Prod.fst := by
    by_contra hu_unm
    have hu_unm' : u ∉ M'.image Prod.fst := hM'fst.symm ▸ hu_unm
    have huc_nM' : (u, c) ∉ M' := fun h => hu_unm' (mem_image.mpr ⟨(u, c), h, rfl⟩)
    let M2 := insert (u, c) M'
    have hM2_le := hMmax M2 (insert_subset hucG hM'sub)
      (fun e1 h1 e2 h2 hne => by
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact ⟨fun h => hu_unm' (mem_image.mpr ⟨e2, h2', h.symm⟩),
            fun h => hc_unm (mem_image.mpr ⟨e2, h2', h.symm⟩)⟩
        · exact ⟨fun h => hu_unm' (mem_image.mpr ⟨e1, h1', h⟩),
            fun h => hc_unm (mem_image.mpr ⟨e1, h1', h⟩)⟩
        · exact hM'm e1 h1' e2 h2' hne)
      (fun e he => by rcases mem_insert.mp he with rfl | he'; exact huW0; exact hM'W0 e he')
      (fun e he => by rcases mem_insert.mp he with rfl | he'; exact hTsub hcT; exact hM'C7 e he')
    rw [card_insert_of_notMem huc_nM', hM'c] at hM2_le; omega
  obtain ⟨e, heM, heu⟩ := mem_image.mp hu_matched
  have huc'M : (u, e.2) ∈ M := by rw [← heu]; exact heM
  have he2C7 : e.2 ∈ C7 := hMC7 e heM
  obtain ⟨c0, hc0U, hrt⟩ := (mem_filter.mp hcT).2
  exact ⟨e.2, mem_filter.mpr ⟨he2C7, c0, hc0U, Relation.ReflTransGen.tail hrt ⟨hTsub hcT, he2C7, u, huW0, hucG, huc'M⟩⟩, huc'M⟩

set_option maxHeartbeats 2400000 in
/-- Shortest-path schedule-shift lemma. -/
lemma k8_shift_to_target {m : ℕ}
    (forbid : Fin m → Finset (Fin 8)) (need : Fin m → ℕ)
    (S : Fin m → Finset (Fin 8))
    (hSc : ∀ i, (S i).card = need i)
    (hSd : ∀ i, Disjoint (S i) (forbid i))
    (Start : Finset (Fin 8))
    (Target : Fin 8 → Prop)
    (hdisj : ∀ c ∈ Start, ¬ Target c)
    (hreach : ∃ c0 ∈ Start, ∃ ct : Fin 8, Target ct ∧
      Relation.ReflTransGen
        (fun c₁ c₂ : Fin 8 => ∃ i : Fin m, c₁ ∈ S i ∧ c₂ ∉ S i ∧ c₂ ∉ forbid i) c0 ct) :
    let Step := fun c₁ c₂ : Fin 8 => ∃ i : Fin m, c₁ ∈ S i ∧ c₂ ∉ S i ∧ c₂ ∉ forbid i
    ∃ (c0 c_end : Fin 8) (S' : Fin m → Finset (Fin 8)),
      c0 ∈ Start ∧ Target c_end ∧ c0 ≠ c_end ∧
      (∀ i, (S' i).card = need i) ∧
      (∀ i, Disjoint (S' i) (forbid i)) ∧
      1 ≤ (Finset.univ.filter fun i => c0 ∈ S i).card ∧
      (Finset.univ.filter fun i => c0 ∈ S' i).card = (Finset.univ.filter fun i => c0 ∈ S i).card - 1 ∧
      (Finset.univ.filter fun i => c_end ∈ S' i).card = (Finset.univ.filter fun i => c_end ∈ S i).card + 1 ∧
      (∀ c : Fin 8, c ≠ c0 → c ≠ c_end →
        (Finset.univ.filter fun i => c ∈ S' i).card = (Finset.univ.filter fun i => c ∈ S i).card) ∧
      (∀ i : Fin m, ∀ c ∈ Start, c ≠ c0 → c ∈ S i → c ∈ S' i) ∧
      (∀ i : Fin m, c_end ∈ S i →
        (∀ c : Fin 8, (∃ cs ∈ Start, Relation.ReflTransGen Step cs c) → ¬ Target c → c ∉ S i) →
        c_end ∈ S' i) := by
  intro Step
  have hRTG_list : ∀ a b : Fin 8, Relation.ReflTransGen Step a b →
      ∃ l : List (Fin 8), l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain Step := fun a b hrt => by
    induction hrt with
    | refl => exact ⟨[a], rfl, rfl, List.isChain_singleton a⟩
    | @tail x y _ hst ih =>
      obtain ⟨l, hh, hl, hc⟩ := ih
      have hlne : l ≠ [] := fun h => by rw [h] at hh; simp at hh
      refine ⟨l ++ [y], by rw [List.head?_append_of_ne_nil _ hlne]; exact hh, by simp,
        List.isChain_append.mpr ⟨hc, List.isChain_singleton y, fun p hp q hq => ?_⟩⟩
      rw [hl] at hp; rw [← Option.mem_some_iff.mp hp]
      rw [← Option.mem_some_iff.mp (by simpa using hq : q ∈ some y)]
      exact hst
  let P (n : ℕ) : Prop := ∃ (l : List (Fin 8)) (c0 ct : Fin 8),
    l.length = n ∧ c0 ∈ Start ∧ Target ct ∧ l.head? = some c0 ∧ l.getLast? = some ct ∧ l.IsChain Step
  have hexP : ∃ n, P n := by
    obtain ⟨c0, hc0, ct, hct, hrt⟩ := hreach
    obtain ⟨l, hh, hl, hc⟩ := hRTG_list c0 ct hrt
    exact ⟨l.length, l, c0, ct, rfl, hc0, hct, hh, hl, hc⟩
  let nmin := Nat.find hexP
  obtain ⟨l, c0, c_end, hlen, hc0S, hcendT, hhead, hlast, hchain⟩ := Nat.find_spec hexP
  have hmin : ∀ m' < nmin, ¬ P m' := fun m' hm' => Nat.find_min hexP hm'
  have hc0_ne_end : c0 ≠ c_end := fun h => hdisj c0 hc0S (h ▸ hcendT)
  have hmem_reach : ∀ x ∈ l, Relation.ReflTransGen Step c0 x := by
    have hgen : ∀ (xs : List (Fin 8)) (a : Fin 8), xs.head? = some a → xs.IsChain Step →
        ∀ x ∈ xs, Relation.ReflTransGen Step a x := by
      intro xs
      induction xs with
      | nil => intro a hh; simp at hh
      | cons hd tl ih =>
        intro a hh hc x hx
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact Relation.ReflTransGen.refl
        · cases tl with
          | nil => simp at hxtl
          | cons b tl2 =>
            rw [List.isChain_cons_cons] at hc
            exact Relation.ReflTransGen.head hc.1 (ih b rfl hc.2 x hxtl)
    exact hgen l c0 hhead hchain
  have hge2 : 2 ≤ l.length := by
    cases l with
    | nil => simp at hhead
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact absurd (hhead.symm.trans hlast) hc0_ne_end
      | cons b tl2 => simp
  have hne_l : l ≠ [] := fun h => by rw [h] at hge2; simp at hge2
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro p q heq
    dsimp only at heq
    by_contra hne
    wlog hlt : p.1 < q.1 generalizing p q
    · exact this heq.symm (Ne.symm hne) (by have := Fin.val_ne_of_ne hne; omega)
    let l' := l.take (p.1 + 1) ++ l.drop (q.1 + 1)
    have hlt_len : l'.length < nmin := by
      simp only [l', List.length_append, List.length_take, List.length_drop]
      have := p.2; have := q.2; omega
    have htake_ne : l.take (p.1 + 1) ≠ [] := by simp [hne_l]
    have hh' : l'.head? = some c0 := by
      rw [List.head?_append_of_ne_nil _ htake_ne]
      cases l with
      | nil => exact absurd rfl hne_l
      | cons a tl => simpa using hhead
    have hlast' : l'.getLast? = some c_end := by
      by_cases hq_last : q.1 + 1 = l.length
      · have hd_nil : l.drop (q.1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp only [l', hd_nil, List.append_nil]
        rw [List.getLast?_eq_getLast_of_ne_nil htake_ne]
        have hgl : (l.take (p.1 + 1)).getLast htake_ne = l[p.1]'p.2 := by
          rw [List.getLast_eq_getElem]; simp
        rw [hgl, heq]
        have : l[q.1]'q.2 = l.getLast hne_l := by rw [List.getLast_eq_getElem]; congr 1; omega
        rw [this, ← List.getLast?_eq_getLast_of_ne_nil hne_l]; exact hlast
      · have hdrop_ne : l.drop (q.1 + 1) ≠ [] := by simp; have := q.2; omega
        rw [List.getLast?_append_of_ne_nil _ hdrop_ne]
        rw [List.getLast?_eq_getLast_of_ne_nil hdrop_ne, List.getLast_drop hdrop_ne]
        rw [← List.getLast?_eq_getLast_of_ne_nil hne_l]; exact hlast
    have hch' : l'.IsChain Step := by
      refine List.isChain_append.mpr ⟨hchain.take (p.1 + 1), hchain.drop (q.1 + 1), fun x hx y hy => ?_⟩
      rw [List.getLast?_eq_getLast_of_ne_nil htake_ne] at hx
      have hgl : (l.take (p.1 + 1)).getLast htake_ne = l[p.1]'p.2 := by
        rw [List.getLast_eq_getElem]; simp
      rw [hgl] at hx; rw [← Option.mem_some_iff.mp hx]
      have hdrop_ne : l.drop (q.1 + 1) ≠ [] := fun h => by rw [h] at hy; simp at hy
      have hq1 : q.1 + 1 < l.length := by
        by_contra hge; exact hdrop_ne (List.drop_eq_nil_of_le (by omega))
      rw [List.head?_drop, List.getElem?_eq_getElem hq1] at hy
      rw [← Option.mem_some_iff.mp hy, heq]
      exact isChain_getElem hchain q.1 hq1
    exact hmin l'.length hlt_len ⟨l', c0, c_end, rfl, hc0S, hcendT, hh', hlast', hch'⟩
  have hno_short : ∀ (r s : ℕ) (hr : r < l.length) (hs : s < l.length), r + 1 < s → ¬ Step (l[r]'hr) (l[s]'hs) := by
    intro r s hr hs hlt hst
    let l' := l.take (r + 1) ++ l.drop s
    have hlt_len : l'.length < nmin := by
      simp only [l', List.length_append, List.length_take, List.length_drop]; omega
    have htake_ne : l.take (r + 1) ≠ [] := by simp [hne_l]
    have hdrop_ne : l.drop s ≠ [] := by simp; omega
    have hh' : l'.head? = some c0 := by
      rw [List.head?_append_of_ne_nil _ htake_ne]
      cases l with | nil => exact absurd rfl hne_l | cons a tl => simpa using hhead
    have hlast' : l'.getLast? = some c_end := by
      rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_eq_getLast_of_ne_nil hdrop_ne, List.getLast_drop hdrop_ne]
      rw [← List.getLast?_eq_getLast_of_ne_nil hne_l]; exact hlast
    have hch' : l'.IsChain Step := by
      refine List.isChain_append.mpr ⟨hchain.take (r + 1), hchain.drop s, fun x hx y hy => ?_⟩
      rw [List.getLast?_eq_getLast_of_ne_nil htake_ne] at hx
      have hgl : (l.take (r + 1)).getLast htake_ne = l[r]'hr := by
        rw [List.getLast_eq_getElem]; simp only [List.getElem_take, List.length_take]; congr 1; omega
      rw [hgl] at hx; rw [← Option.mem_some_iff.mp hx]
      rw [List.head?_drop, List.getElem?_eq_getElem hs] at hy
      rw [← Option.mem_some_iff.mp hy]; exact hst
    exact hmin l'.length hlt_len ⟨l', c0, c_end, rfl, hc0S, hcendT, hh', hlast', hch'⟩
  have htail_notS : ∀ (r : ℕ) (hr : r < l.length), 0 < r → l[r]'hr ∉ Start := by
    intro r hr hpos hmemS
    let l' := l.drop r
    have hlt_len : l'.length < nmin := by simp only [l', List.length_drop]; omega
    have hdrop_ne : l' ≠ [] := by simp [l']; omega
    have hh' : l'.head? = some (l[r]'hr) := by rw [List.head?_drop, List.getElem?_eq_getElem hr]
    have hlast' : l'.getLast? = some c_end := by
      rw [List.getLast?_eq_getLast_of_ne_nil hdrop_ne, List.getLast_drop hdrop_ne]
      rw [← List.getLast?_eq_getLast_of_ne_nil hne_l]; exact hlast
    exact hmin l'.length hlt_len ⟨l', l[r]'hr, c_end, rfl, hmemS, hcendT, hh', hlast', hchain.drop r⟩
  have hpref_notT : ∀ (r : ℕ) (hr : r < l.length), r + 1 < l.length → ¬ Target (l[r]'hr) := by
    intro r hr hlt hT
    let l' := l.take (r + 1)
    have hlt_len : l'.length < nmin := by simp only [l', List.length_take]; omega
    have htake_ne : l' ≠ [] := by simp [l', hne_l]
    have hh' : l'.head? = some c0 := by
      cases l with | nil => exact absurd rfl hne_l | cons a tl => simpa [l'] using hhead
    have hlast' : l'.getLast? = some (l[r]'hr) := by
      rw [List.getLast?_eq_getLast_of_ne_nil htake_ne, List.getLast_eq_getElem]
      simp [l', Nat.min_eq_left (by omega : r + 1 ≤ l.length)]
    exact hmin l'.length hlt_len ⟨l', c0, l[r]'hr, rfl, hc0S, hT, hh', hlast', hchain.take (r + 1)⟩
  let Elen := l.length - 1
  have hElen_pos : 0 < Elen := by omega
  have hstep_k : ∀ k : Fin Elen, Step (l[k.1]'(by omega)) (l[k.1 + 1]'(by omega)) := fun k =>
    isChain_getElem hchain k.1 (by have := k.2; omega)
  choose v hv_in hv_nin hv_nf using hstep_k
  have hv_inj : Function.Injective v := fun a b hab => by
    by_contra hne
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this b a hab.symm (Ne.symm hne) (by have := Fin.val_ne_of_ne hne; omega)
    have hst : Step (l[a.1]'(by have := a.2; omega)) (l[b.1 + 1]'(by have := b.2; omega)) :=
      ⟨v a, hv_in a, hab ▸ hv_nin b, hab ▸ hv_nf b⟩
    exact hno_short a.1 (b.1 + 1) (by have := a.2; omega) (by have := b.2; omega) (by omega) hst
  let S' : Fin m → Finset (Fin 8) := fun i =>
    if h : ∃ k : Fin Elen, v k = i then
      let k := Classical.choose h
      insert (l[k.1 + 1]'(by have := k.2; omega)) ((S i).erase (l[k.1]'(by have := k.2; omega)))
    else S i
  have hS'_at : ∀ k : Fin Elen, S' (v k) = insert (l[k.1 + 1]'(by have := k.2; omega)) ((S (v k)).erase (l[k.1]'(by have := k.2; omega))) := fun k => by
    dsimp only [S']
    rw [dif_pos ⟨k, rfl⟩]
    have hkeq : Classical.choose (⟨k, rfl⟩ : ∃ k' : Fin Elen, v k' = v k) = k :=
      hv_inj (Classical.choose_spec (⟨k, rfl⟩ : ∃ k' : Fin Elen, v k' = v k))
    simp only [hkeq]
  have hS'_other : ∀ i : Fin m, (∀ k : Fin Elen, v k ≠ i) → S' i = S i := fun i hall => by
    dsimp only [S']; rw [dif_neg (by push Not; exact hall)]
  have hhead_eq : l[0]'(by omega) = c0 := by
    cases l with | nil => exact absurd rfl hne_l | cons a tl => simpa using hhead
  have hlast_eq : l[Elen]'(by omega) = c_end := by
    rw [List.getLast?_eq_getLast_of_ne_nil hne_l, List.getLast_eq_getElem] at hlast
    exact Option.some.inj hlast
  have hl_inj : ∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), l[a]'ha = l[b]'hb → a = b := fun a b ha hb h =>
    hnodup.getElem_inj_iff.mp h
  have hAct_card : ∀ c : Fin 8,
      (c = c0 → (Finset.univ.filter fun i => c ∈ S' i).card = (Finset.univ.filter fun i => c ∈ S i).card - 1) ∧
      (c = c_end → (Finset.univ.filter fun i => c ∈ S' i).card = (Finset.univ.filter fun i => c ∈ S i).card + 1) ∧
      (c ≠ c0 → c ≠ c_end → (Finset.univ.filter fun i => c ∈ S' i).card = (Finset.univ.filter fun i => c ∈ S i).card) := by
    intro c
    by_cases hc_l : ∃ r : Fin l.length, l[r.1]'r.2 = c
    · obtain ⟨r, hr_eq⟩ := hc_l
      have hc_iff_k : ∀ k : Fin Elen, c ∈ S' (v k) ↔ (r.1 = k.1 + 1 ∨ (r.1 ≠ k.1 ∧ c ∈ S (v k))) := fun k => by
        rw [hS'_at k, mem_insert, mem_erase]
        constructor
        · rintro (h | ⟨hne, hmem⟩)
          · left; exact hl_inj r.1 (k.1 + 1) r.2 (by have := k.2; omega) (hr_eq.trans h)
          · right; exact ⟨fun heq => hne (hr_eq.symm.trans (by congr 1)), hmem⟩
        · rintro (heq | ⟨hne, hmem⟩)
          · left; rw [← hr_eq]; congr 1
          · right; exact ⟨fun heq => hne (hl_inj r.1 k.1 r.2 (by have := k.2; omega) (hr_eq.trans heq)), hmem⟩
      by_cases hr0 : r.1 = 0
      · have hcc0 : c = c0 := hr_eq.symm.trans (by rw [← hhead_eq]; congr 1)
        refine ⟨fun _ => ?_, fun h => absurd (hcc0.symm.trans h) hc0_ne_end, fun h => absurd hcc0 h⟩
        let k0 : Fin Elen := ⟨0, hElen_pos⟩
        have hact_eq : (Finset.univ.filter fun i => c ∈ S' i) = (Finset.univ.filter fun i => c ∈ S i).erase (v k0) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_erase]
          by_cases hi : ∃ k : Fin Elen, v k = i
          · obtain ⟨k, rfl⟩ := hi
            rw [hc_iff_k k]
            have hne_vk : v k ≠ v k0 ↔ k.1 ≠ 0 := ⟨fun h heq => h (congrArg v (Fin.ext heq)), fun h heq => h (congrArg Fin.val (hv_inj heq))⟩
            rw [hne_vk, hr0]
            constructor
            · rintro (h | ⟨hne, hm⟩); omega; exact ⟨hne.symm, hm⟩
            · rintro ⟨hne, hm⟩; exact Or.inr ⟨hne.symm, hm⟩
          · push Not at hi; rw [hS'_other i hi]
            exact ⟨fun h => ⟨(hi k0).symm, h⟩, fun h => h.2⟩
        have hv0_mem : v k0 ∈ Finset.univ.filter fun i => c ∈ S i :=
          mem_filter.mpr ⟨mem_univ _, by rw [← hr_eq]; convert hv_in k0 using 2⟩
        rw [hact_eq, card_erase_of_mem hv0_mem]
      · by_cases hrE : r.1 = Elen
        · have hccE : c = c_end := hr_eq.symm.trans (by rw [← hlast_eq]; congr 1)
          refine ⟨fun h => absurd (h.symm.trans hccE) hc0_ne_end, fun _ => ?_, fun _ h => absurd hccE h⟩
          let kL : Fin Elen := ⟨Elen - 1, by omega⟩
          have hact_eq : (Finset.univ.filter fun i => c ∈ S' i) = insert (v kL) (Finset.univ.filter fun i => c ∈ S i) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
            by_cases hi : ∃ k : Fin Elen, v k = i
            · obtain ⟨k, rfl⟩ := hi
              rw [hc_iff_k k]
              have heq_vk : v k = v kL ↔ k.1 = Elen - 1 :=
                ⟨fun h => congrArg Fin.val (hv_inj h), fun h => congrArg v (Fin.ext h)⟩
              rw [heq_vk]; have hklt := k.2
              constructor
              · rintro (h | ⟨_, hm⟩); left; omega; right; exact hm
              · rintro (h | hm); left; omega; right; exact ⟨by omega, hm⟩
            · push Not at hi; rw [hS'_other i hi]
              exact ⟨fun h => Or.inr h, fun h => h.resolve_left (hi kL).symm⟩
          have hvL_nmem : v kL ∉ Finset.univ.filter fun i => c ∈ S i := fun h => by
            have hm := (mem_filter.mp h).2
            rw [← hr_eq] at hm
            exact hv_nin kL (by convert hm using 2; dsimp only [kL]; omega)
          rw [hact_eq, card_insert_of_notMem hvL_nmem]
        · have hne0 : c ≠ c0 := fun h => hr0 (hl_inj r.1 0 r.2 (by omega) (hr_eq.trans (h.trans hhead_eq.symm)))
          have hneE : c ≠ c_end := fun h => hrE (hl_inj r.1 Elen r.2 (by omega) (hr_eq.trans (h.trans hlast_eq.symm)))
          refine ⟨fun h => absurd h hne0, fun h => absurd h hneE, fun _ _ => ?_⟩
          let k1 : Fin Elen := ⟨r.1 - 1, by have := r.2; omega⟩
          let k2 : Fin Elen := ⟨r.1, by have := r.2; omega⟩
          have hact_eq : (Finset.univ.filter fun i => c ∈ S' i) =
              insert (v k1) ((Finset.univ.filter fun i => c ∈ S i).erase (v k2)) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
            by_cases hi : ∃ k : Fin Elen, v k = i
            · obtain ⟨k, rfl⟩ := hi
              rw [hc_iff_k k]
              have h1 : v k = v k1 ↔ k.1 = r.1 - 1 :=
                ⟨fun h => congrArg Fin.val (hv_inj h), fun h => congrArg v (Fin.ext h)⟩
              have h2 : v k ≠ v k2 ↔ k.1 ≠ r.1 :=
                ⟨fun h heq => h (congrArg v (Fin.ext heq)), fun h heq => h (congrArg Fin.val (hv_inj heq))⟩
              rw [h1, h2]; constructor
              · rintro (h | ⟨hn, hm⟩); left; omega; right; exact ⟨hn.symm, hm⟩
              · rintro (h | ⟨hn, hm⟩); left; omega; right; exact ⟨hn.symm, hm⟩
            · push Not at hi; rw [hS'_other i hi]
              exact ⟨fun h => Or.inr ⟨(hi k2).symm, h⟩, fun h => (h.resolve_left (hi k1).symm).2⟩
          have hv2_mem : v k2 ∈ Finset.univ.filter fun i => c ∈ S i :=
            mem_filter.mpr ⟨mem_univ _, by rw [← hr_eq]; convert hv_in k2 using 2⟩
          have hv1_nmem : v k1 ∉ Finset.univ.filter fun i => c ∈ S i := fun h => by
            have hm := (mem_filter.mp h).2; rw [← hr_eq] at hm
            exact hv_nin k1 (by convert hm using 2; dsimp only [k1]; omega)
          rw [hact_eq, card_insert_of_notMem (fun h => hv1_nmem (mem_of_mem_erase h)), card_erase_of_mem hv2_mem]
          have : 1 ≤ (Finset.univ.filter fun i => c ∈ S i).card := card_pos.mpr ⟨v k2, hv2_mem⟩; omega
    · push Not at hc_l
      have hne0 : c ≠ c0 := fun h => hc_l ⟨0, by omega⟩ (hhead_eq.trans h.symm)
      have hneE : c ≠ c_end := fun h => hc_l ⟨Elen, by omega⟩ (hlast_eq.trans h.symm)
      refine ⟨fun h => absurd h hne0, fun h => absurd h hneE, fun _ _ => ?_⟩
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
      by_cases hi : ∃ k : Fin Elen, v k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [hS'_at k, mem_insert, mem_erase]
        have h1 : c ≠ l[k.1 + 1]'(by have := k.2; omega) := fun h => hc_l ⟨k.1 + 1, by have := k.2; omega⟩ h.symm
        have h2 : c ≠ l[k.1]'(by have := k.2; omega) := fun h => hc_l ⟨k.1, by have := k.2; omega⟩ h.symm
        simp [h1, h2]
      · push Not at hi; rw [hS'_other i hi]
  refine ⟨c0, c_end, S', hc0S, hcendT, hc0_ne_end, ?_, ?_, ?_, (hAct_card c0).1 rfl, (hAct_card c_end).2.1 rfl,
    fun c h1 h2 => (hAct_card c).2.2 h1 h2, ?_, ?_⟩
  · intro i
    by_cases hi : ∃ k : Fin Elen, v k = i
    · obtain ⟨k, rfl⟩ := hi; rw [hS'_at k]
      rw [card_insert_of_notMem (fun h => hv_nin k (mem_of_mem_erase h)), card_erase_of_mem (hv_in k), hSc (v k)]
      have : 1 ≤ (S (v k)).card := card_pos.mpr ⟨_, hv_in k⟩; rw [hSc (v k)] at this; omega
    · push Not at hi; rw [hS'_other i hi]; exact hSc i
  · intro i
    by_cases hi : ∃ k : Fin Elen, v k = i
    · obtain ⟨k, rfl⟩ := hi; rw [hS'_at k]
      exact disjoint_insert_left.mpr ⟨hv_nf k, (hSd (v k)).mono_left (erase_subset _ _)⟩
    · push Not at hi; rw [hS'_other i hi]; exact hSd i
  · let k0 : Fin Elen := ⟨0, hElen_pos⟩
    exact card_pos.mpr ⟨v k0, mem_filter.mpr ⟨mem_univ _, hhead_eq ▸ hv_in k0⟩⟩
  · intro i c hcS hnc0 hci
    by_cases hi : ∃ k : Fin Elen, v k = i
    · obtain ⟨k, rfl⟩ := hi; rw [hS'_at k]
      refine mem_insert_of_mem (mem_erase.mpr ⟨fun h => ?_, hci⟩)
      by_cases hk0 : k.1 = 0
      · exact hnc0 (h.trans (by rw [← hhead_eq]; congr 1))
      · exact htail_notS k.1 (by have := k.2; omega) (by omega) (h ▸ hcS)
    · push Not at hi; rw [hS'_other i hi]; exact hci
  · intro i hci hnone
    by_cases hi : ∃ k : Fin Elen, v k = i
    · obtain ⟨k, rfl⟩ := hi
      exfalso
      have hreach_k : ∃ cs ∈ Start, Relation.ReflTransGen Step cs (l[k.1]'(by have := k.2; omega)) :=
        ⟨c0, hc0S, hmem_reach (l[k.1]'(by have := k.2; omega)) (List.getElem_mem _)⟩
      exact hnone (l[k.1]'(by have := k.2; omega)) hreach_k (hpref_notT k.1 (by have := k.2; omega) (by have := k.2; omega)) (hv_in k)
    · push Not at hi; rw [hS'_other i hi]; exact hci

/-- Helper: convert a proper `L`-list-edge-coloring `f_col` of `G ⊆ Fin m × Fin 8` into
`MQF : Fin 8 → Finset Block13` with all required matching, disjointness, and degree properties. -/
lemma k8_mqf_of_proper_edge_color {m : ℕ}
    (_L : Finset Block13)
    (F Q W : Block13) (hFdjQ : Disjoint F Q) (hWQ : W ⊆ Q)
    (eW : Fin m ≃ ↑W)
    (S : Fin 8 → Block13)
    (EQQ EQF : Finset Block13)
    (hEQQ_subQ : ∀ e ∈ EQQ, e ⊆ Q)
    (col : Block13 → Fin 8)
    (forbid8 : Fin m → Finset (Fin 8))
    (hforbid8 : ∀ i c, c ∉ forbid8 i →
      (eW i).1 ∉ S c ∧ ∀ e' ∈ EQQ, col e' = c → (eW i).1 ∉ e')
    (NQF : Fin 13 → Block13)
    (hNQF_subF : ∀ u ∈ Q, NQF u ⊆ F)
    (hNQF_mem : ∀ u ∈ Q, ∀ f ∈ NQF u, ({u, f} : Block13) ∈ EQF)
    (need : Fin m → ℕ)
    (G : Finset (Fin m × Fin 8))
    (hG_nf : ∀ e ∈ G, e.2 ∉ forbid8 e.1)
    (hG_deg : ∀ i : Fin m, (G.filter fun e => e.1 = i).card = need i)
    (f_col : Fin m × Fin 8 → Fin 13)
    (hf_in : ∀ e ∈ G, f_col e ∈ NQF (eW e.1).1 \ S e.2)
    (hf_prop : ∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → f_col e₁ ≠ f_col e₂) :
    ∃ MQF : Fin 8 → Finset Block13,
      (∀ c, MQF c ⊆ EQF) ∧
      (∀ c, ∀ e₁ ∈ MQF c, ∀ e₂ ∈ MQF c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ MQF c, Disjoint e (S c)) ∧
      (∀ c, ∀ e ∈ MQF c, ∀ e' ∈ EQQ, col e' = c → Disjoint e e') ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (MQF c₁) (MQF c₂)) ∧
      (∀ i : Fin m, ((EQF.filter fun e => (eW i).1 ∈ e) ∩ Finset.univ.biUnion MQF).card = need i) := by
  let mkEdge (e : Fin m × Fin 8) : Block13 := {(eW e.1).1, f_col e}
  let MQF (c : Fin 8) : Finset Block13 := (G.filter fun e => e.2 = c).image mkEdge
  have hmem_Q : ∀ i : Fin m, (eW i).1 ∈ Q := fun i => hWQ (eW i).2
  have hmem_F : ∀ e ∈ G, f_col e ∈ F := fun e he => hNQF_subF _ (hmem_Q e.1) (mem_sdiff.mp (hf_in e he)).1
  have hpair_eq : ∀ e₁ ∈ G, ∀ e₂ ∈ G, mkEdge e₁ = mkEdge e₂ → e₁.1 = e₂.1 ∧ f_col e₁ = f_col e₂ := fun e1 h1 e2 h2 heq => by
    have hu1 : (eW e1.1).1 ∈ mkEdge e2 := heq ▸ mem_insert_self _ _
    have hf1 : f_col e1 ∈ mkEdge e2 := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hu1_eq : (eW e1.1).1 = (eW e2.1).1 := by
      rcases (by simpa [mkEdge] using hu1 : (eW e1.1).1 = (eW e2.1).1 ∨ (eW e1.1).1 = f_col e2) with h | h
      · exact h
      · exact absurd (h ▸ hmem_Q e1.1) (disjoint_left.mp hFdjQ (hmem_F e2 h2))
    have hf1_eq : f_col e1 = f_col e2 := by
      rcases (by simpa [mkEdge] using hf1 : f_col e1 = (eW e2.1).1 ∨ f_col e1 = f_col e2) with h | h
      · exact absurd (h ▸ hmem_F e1 h1) (disjoint_right.mp hFdjQ (hmem_Q e2.1))
      · exact h
    exact ⟨eW.injective (Subtype.ext hu1_eq), hf1_eq⟩
  refine ⟨MQF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c b hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    exact hNQF_mem _ (hmem_Q e.1) _ (mem_sdiff.mp (hf_in e (mem_filter.mp he).1)).1
  · intro c b1 h1 b2 h2 hne
    obtain ⟨e1, he1, rfl⟩ := mem_image.mp h1; obtain ⟨e2, he2, rfl⟩ := mem_image.mp h2
    have h1G := (mem_filter.mp he1).1; have h1c := (mem_filter.mp he1).2
    have h2G := (mem_filter.mp he2).1; have h2c := (mem_filter.mp he2).2
    have hene : e1 ≠ e2 := fun h => hne (by rw [h])
    have hfne : f_col e1 ≠ f_col e2 := hf_prop e1 h1G e2 h2G hene (Or.inr (h1c.trans h2c.symm))
    have hune : (eW e1.1).1 ≠ (eW e2.1).1 := fun h => by
      have hi : e1.1 = e2.1 := eW.injective (Subtype.ext h)
      exact hene (Prod.ext hi (h1c.trans h2c.symm))
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    simp only [mkEdge, mem_insert, mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hune h
    · exact disjoint_left.mp hFdjQ (hmem_F e2 h2G) (h ▸ hmem_Q e1.1)
    · exact disjoint_left.mp hFdjQ (hmem_F e1 h1G) (h ▸ hmem_Q e2.1)
    · exact hfne h
  · intro c b hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    have heG := (mem_filter.mp he).1; have hec := (mem_filter.mp he).2
    have hnf := hforbid8 e.1 c (hec ▸ hG_nf e heG)
    have hfnS := (mem_sdiff.mp (hf_in e heG)).2
    refine disjoint_left.mpr fun x hx hxS => ?_
    rcases (by simpa [mkEdge] using hx : x = (eW e.1).1 ∨ x = f_col e) with rfl | rfl
    · exact hnf.1 hxS
    · exact hfnS (hec.symm ▸ hxS)
  · intro c b hb e' he' he'c
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    have heG := (mem_filter.mp he).1; have hec := (mem_filter.mp he).2
    have hnf := hforbid8 e.1 c (hec ▸ hG_nf e heG)
    refine disjoint_left.mpr fun x hx hxe' => ?_
    rcases (by simpa [mkEdge] using hx : x = (eW e.1).1 ∨ x = f_col e) with rfl | rfl
    · exact hnf.2 e' he' he'c hxe'
    · exact disjoint_left.mp hFdjQ (hmem_F e heG) (hEQQ_subQ e' he' hxe')
  · intro c1 c2 hne
    refine disjoint_left.mpr fun b hb1 hb2 => ?_
    obtain ⟨e1, he1, rfl⟩ := mem_image.mp hb1; obtain ⟨e2, he2, heq⟩ := mem_image.mp hb2
    have h1G := (mem_filter.mp he1).1; have h1c := (mem_filter.mp he1).2
    have h2G := (mem_filter.mp he2).1; have h2c := (mem_filter.mp he2).2
    obtain ⟨hi, hf⟩ := hpair_eq e2 h2G e1 h1G heq
    have hene : e2 ≠ e1 := fun h => hne (h1c.symm.trans (h ▸ h2c))
    exact hf_prop e2 h2G e1 h1G hene (Or.inl hi) hf
  · intro i
    have heq : (EQF.filter fun b => (eW i).1 ∈ b) ∩ Finset.univ.biUnion MQF =
        (G.filter fun e => e.1 = i).image mkEdge := by
      ext b; simp only [mem_inter, mem_filter, mem_biUnion, mem_univ, true_and, mem_image, MQF]
      constructor
      · rintro ⟨⟨_, hub⟩, c, e, ⟨heG, _⟩, rfl⟩
        have he1 : e.1 = i := by
          rcases (by simpa [mkEdge] using hub : (eW i).1 = (eW e.1).1 ∨ (eW i).1 = f_col e) with h | h
          · exact (eW.injective (Subtype.ext h)).symm
          · exact absurd (h ▸ hmem_Q i) (disjoint_left.mp hFdjQ (hmem_F e heG))
        exact ⟨e, ⟨heG, he1⟩, rfl⟩
      · rintro ⟨e, ⟨heG, he1⟩, rfl⟩
        refine ⟨⟨hNQF_mem _ (hmem_Q e.1) _ (mem_sdiff.mp (hf_in e heG)).1,
            he1 ▸ mem_insert_self _ _⟩,
          e.2, e, ⟨heG, rfl⟩, rfl⟩
    have hinj : Set.InjOn mkEdge ((G.filter fun e => e.1 = i) : Set (Fin m × Fin 8)) := fun e1 h1 e2 h2 hmk => by
      have h1G := (mem_filter.mp (mem_coe.mp h1)).1; have h1i := (mem_filter.mp (mem_coe.mp h1)).2
      have h2G := (mem_filter.mp (mem_coe.mp h2)).1; have h2i := (mem_filter.mp (mem_coe.mp h2)).2
      by_contra hne
      have hf := (hpair_eq e1 h1G e2 h2G hmk).2
      exact hf_prop e1 h1G e2 h2G hne (Or.inl (h1i.trans h2i.symm)) hf
    rw [heq, card_image_of_injOn hinj, hG_deg i]

set_option maxHeartbeats 2400000 in
/-- Direct coloring for the unique `k_4 = 2`, `r = 1`, `R = {c_*}`, `A ⊆ W_2` escape case!
Here `m = 4`, `A = {i : Fin 4 | c_* ∈ S_0 i}` has `A.card = 2` (if `w c_* = 5`) or `3` (if `w c_* = 4`),
every `i ∈ A` has `dExtF i = 2, need i = 1, i ≠ i_s`, and `|(af i) \ forbid8 i| = 2`. -/
lemma k8_direct_r1_color
    (w : Fin 8 → ℕ) (c0 : Fin 8)
    (hw_le4 : ∀ c : Fin 8, c ≠ c0 → w c ≤ 4)
    (hw_c0 : w c0 ≤ 5)
    (dExtF : Fin 4 → ℕ) (i_s : Fin 4)
    (need : Fin 4 → ℕ)
    (hneed : ∀ i : Fin 4, need i = if i = i_s then 2 - dExtF i else 3 - dExtF i)
    (forbid8 af : Fin 4 → Finset (Fin 8))
    (L : Fin 4 × Fin 8 → Finset (Fin 13))
    (hL_std : ∀ i c, c ∉ forbid8 i → c ∉ af i → 1 ≤ need i → min 6 (7 - w c) - min 1 (dExtF i) ≤ (L (i, c)).card)
    (hL_af : ∀ i c, dExtF i = 2 → c ∉ forbid8 i → c ∈ af i → 5 - w c ≤ (L (i, c)).card)
    (S_0 : Fin 4 → Finset (Fin 8))
    (hSc : ∀ i, (S_0 i).card = need i)
    (hSd : ∀ i, Disjoint (S_0 i) (forbid8 i ∪ af i))
    (c_star : Fin 8)
    (hload7 : (Finset.univ.filter fun i => c_star ∈ S_0 i).card + w c_star = 7)
    (hA_d2 : ∀ i : Fin 4, c_star ∈ S_0 i → dExtF i = 2 ∧ i ≠ i_s)
    (hA_af2 : ∀ i : Fin 4, c_star ∈ S_0 i → 2 ≤ ((af i) \ forbid8 i).card)
    (hA_af_nc : ∀ i : Fin 4, c_star ∈ S_0 i → c_star ∉ af i)
    (hw5_hit : w c_star = 5 → ∀ i : Fin 4, c_star ∉ S_0 i → 1 ≤ dExtF i ∧ c_star ∈ forbid8 i) :
    ∃ (G : Finset (Fin 4 × Fin 8)) (f_col : Fin 4 × Fin 8 → Fin 13),
      (∀ e ∈ G, e.2 ∉ forbid8 e.1) ∧
      (∀ i : Fin 4, (G.filter fun e => e.1 = i).card = need i) ∧
      (∀ e ∈ G, f_col e ∈ L e) ∧
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → f_col e₁ ≠ f_col e₂) := by
  let A := Finset.univ.filter fun i : Fin 4 => c_star ∈ S_0 i
  have hA_load : A.card + w c_star = 7 := hload7
  have hA_le3 : A.card ≤ 3 := by
    have hsub : A ⊆ Finset.univ.erase i_s := fun i hi =>
      mem_erase.mpr ⟨(hA_d2 i (mem_filter.mp hi).2).2, mem_univ i⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  have hw_ge4 : 4 ≤ w c_star := by omega
  have hw_le5 : w c_star ≤ 5 := by
    by_cases h : c_star = c0; rw [h]; exact hw_c0; have := hw_le4 c_star h; omega
  have hadd1 : ∀ (G0 : Finset (Fin 4 × Fin 8)) (f0 : Fin 4 × Fin 8 → Fin 13)
      (e0 : Fin 4 × Fin 8), e0 ∉ G0 →
      (G0.filter fun e => e.1 = e0.1 ∨ e.2 = e0.2).card < (L e0).card →
      ∃ f1 : Fin 4 × Fin 8 → Fin 13,
        (∀ e ∈ G0, f1 e = f0 e) ∧
        f1 e0 ∈ L e0 ∧
        (∀ e ∈ G0, (e.1 = e0.1 ∨ e.2 = e0.2) → f1 e0 ≠ f1 e) := fun G0 f0 e0 he0n hlt => by
    let used := (G0.filter fun e => e.1 = e0.1 ∨ e.2 = e0.2).image f0
    have hult : used.card < (L e0).card := card_image_le.trans_lt hlt
    have hex : ∃ x ∈ L e0, x ∉ used := by
      by_contra h; push Not at h; exact absurd ((card_le_card h).trans_lt hult) (lt_irrefl _)
    obtain ⟨x, hxL, hxu⟩ := hex
    refine ⟨fun e => if e = e0 then x else f0 e, fun e he => by dsimp only; rw [if_neg (fun h : e = e0 => he0n (h ▸ he))],
      by simp [hxL], fun e he hadj => ?_⟩
    have hne : e ≠ e0 := fun h => he0n (h ▸ he)
    dsimp only; rw [if_pos rfl, if_neg hne]
    intro heq; exact hxu (heq ▸ mem_image_of_mem f0 (mem_filter.mpr ⟨he, hadj⟩))
  -- Build by greedy list-coloring on at most 5 edges in a fixed peeling order!
  have hpeel : ∀ (G : Finset (Fin 4 × Fin 8)) (ord : List (Fin 4 × Fin 8)),
      ord.Nodup → (∀ e, e ∈ G ↔ e ∈ ord) →
      (∀ (k : ℕ) (hk : k < ord.length),
        let e := ord[k]'hk
        let prev := (ord.take k).toFinset
        (prev.filter fun e' => e'.1 = e.1 ∨ e'.2 = e.2).card < (L e).card) →
      ∃ f : Fin 4 × Fin 8 → Fin 13,
        (∀ e ∈ G, f e ∈ L e) ∧
        (∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → f e₁ ≠ f e₂) := by
    intro G ord hnod hiff hdeg
    suffices h : ∀ n : ℕ, n ≤ ord.length →
        ∃ f : Fin 4 × Fin 8 → Fin 13,
          (∀ e ∈ (ord.take n).toFinset, f e ∈ L e) ∧
          (∀ e₁ ∈ (ord.take n).toFinset, ∀ e₂ ∈ (ord.take n).toFinset, e₁ ≠ e₂ →
            (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → f e₁ ≠ f e₂) by
      obtain ⟨f, hfL, hfp⟩ := h ord.length le_rfl
      have hGeq : (ord.take ord.length).toFinset = G := by
        ext e; rw [List.take_length, List.mem_toFinset, hiff]
      rw [hGeq] at hfL hfp; exact ⟨f, hfL, hfp⟩
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ => ⟨0, by omega⟩, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | succ n ih =>
      intro hle
      obtain ⟨f0, hf0L, hf0p⟩ := ih (by omega)
      let e0 := ord[n]'(by omega)
      let G0 := (ord.take n).toFinset
      have he0_nG0 : e0 ∉ G0 := by
        simp only [G0, List.mem_toFinset]
        intro hmem
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
        simp only [List.length_take, List.getElem_take] at hk hkeq
        have hlt : k < n := by omega
        have heq_idx : k = n := hnod.getElem_inj_iff.mp hkeq
        omega
      obtain ⟨f1, hf1_eq, hf1_L, hf1_ne⟩ := hadd1 G0 f0 e0 he0_nG0 (hdeg n (by omega))
      have hG1 : (ord.take (n + 1)).toFinset = insert e0 G0 := by
        ext e; simp only [G0, List.mem_toFinset, mem_insert, List.take_succ_eq_append_getElem (by omega : n < ord.length),
          List.mem_append, List.mem_singleton, e0]; tauto
      rw [hG1]
      refine ⟨f1, fun e he => ?_, fun e1 h1 e2 h2 hne hadj => ?_⟩
      · rcases mem_insert.mp he with rfl | he0'
        · exact hf1_L
        · rw [hf1_eq e he0']; exact hf0L e he0'
      · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact hf1_ne e2 h2' (hadj.imp Eq.symm Eq.symm)
        · exact (hf1_ne e1 h1' hadj).symm
        · rw [hf1_eq e1 h1', hf1_eq e2 h2']; exact hf0p e1 h1' e2 h2' hne hadj
  -- Now split on w c_star = 4 (|A| = 3) vs w c_star = 5 (|A| = 2)!
  by_cases hw4 : w c_star = 4
  · -- Case 1: w c_star = 4, |A| = 3, so A = Finset.univ.erase i_s!
    have hA_eq : A = Finset.univ.erase i_s := eq_of_subset_of_card_le
      (fun i hi => mem_erase.mpr ⟨(hA_d2 i (mem_filter.mp hi).2).2, mem_univ i⟩)
      (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
    obtain ⟨u1, hu1A⟩ := card_pos.mp (by omega : 0 < A.card)
    have hu1_c : c_star ∈ S_0 u1 := (mem_filter.mp hu1A).2
    -- Pick c_af ∈ af u1 \ forbid8 u1 with c_af ≠ c0!
    have hex_caf : ∃ c_af ∈ af u1 \ forbid8 u1, c_af ≠ c0 := by
      have h2 := hA_af2 u1 hu1_c
      by_cases hc0m : c0 ∈ af u1 \ forbid8 u1
      · obtain ⟨c', hc'⟩ := card_pos.mp (by rw [card_erase_of_mem hc0m]; omega : 0 < ((af u1 \ forbid8 u1).erase c0).card)
        exact ⟨c', mem_of_mem_erase hc', (mem_erase.mp hc').1⟩
      · obtain ⟨c', hc'⟩ := card_pos.mp (by omega : 0 < (af u1 \ forbid8 u1).card)
        exact ⟨c', hc', fun h => hc0m (h ▸ hc')⟩
    obtain ⟨c_af, hcaf_mem, hcaf_nc0⟩ := hex_caf
    have hcaf_af : c_af ∈ af u1 := (mem_sdiff.mp hcaf_mem).1
    have hcaf_nf : c_af ∉ forbid8 u1 := (mem_sdiff.mp hcaf_mem).2
    have hcaf_ncs : c_af ≠ c_star := fun h => hA_af_nc u1 hu1_c (h ▸ hcaf_af)
    have hA2_card : (A.erase u1).card = 2 := by rw [card_erase_of_mem hu1A]; omega
    obtain ⟨u2, u3, hu23, hA2_eq⟩ := card_eq_two.mp hA2_card
    have hu2A : u2 ∈ A := mem_of_mem_erase (hA2_eq.symm ▸ mem_insert_self _ _)
    have hu3A : u3 ∈ A := mem_of_mem_erase (hA2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    have hu21 : u2 ≠ u1 := (mem_erase.mp (hA2_eq.symm ▸ mem_insert_self _ _)).1
    have hu31 : u3 ≠ u1 := (mem_erase.mp (hA2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hu1s : u1 ≠ i_s := (hA_d2 u1 hu1_c).2
    have hu2s : u2 ≠ i_s := (hA_d2 u2 (mem_filter.mp hu2A).2).2
    have hu3s : u3 ≠ i_s := (hA_d2 u3 (mem_filter.mp hu3A).2).2
    -- Build G = {(u1, c_af), (u2, c_star), (u3, c_star)} ∪ {(i_s, c) | c ∈ S_0 i_s}!
    let sList : List (Fin 8) :=
      if h : c0 ∈ S_0 i_s then c0 :: ((S_0 i_s).erase c0).toList
      else if h2 : c_af ∈ S_0 i_s then c_af :: ((S_0 i_s).erase c_af).toList
      else (S_0 i_s).toList
    have hsList_nodup : sList.Nodup := by
      dsimp only [sList]; split_ifs with h1 h2
      · rw [List.nodup_cons]; exact ⟨by simp, Finset.nodup_toList _⟩
      · rw [List.nodup_cons]; exact ⟨by simp, Finset.nodup_toList _⟩
      · exact Finset.nodup_toList _
    have hsList_mem : ∀ c : Fin 8, c ∈ sList ↔ c ∈ S_0 i_s := fun c => by
      dsimp only [sList]; split_ifs with h1 h2
      · simp only [List.mem_cons, mem_toList, mem_erase]; by_cases h : c = c0; subst h; simp [h1]; simp [h]
      · simp only [List.mem_cons, mem_toList, mem_erase]; by_cases h : c = c_af; subst h; simp [h2]; simp [h]
      · exact mem_toList
    have hsList_len : sList.length ≤ 2 := by
      have h1 : sList.length = (S_0 i_s).card := by
        rw [← List.toFinset_card_of_nodup hsList_nodup]
        congr 1; ext c; rw [List.mem_toFinset, hsList_mem]
      rw [h1, hSc i_s, hneed i_s, if_pos rfl]; omega
    -- Order: [(u1, c_af), (u2, c_star), (u3, c_star)] ++ sList.map (i_s, ·)
    let ord : List (Fin 4 × Fin 8) := [(u1, c_af), (u2, c_star), (u3, c_star)] ++ sList.map (fun c => (i_s, c))
    have hord_nodup : ord.Nodup := by
      refine List.nodup_append.mpr ⟨?_, hsList_nodup.map (fun _ _ h => congrArg Prod.snd h), ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨fun h => hu21 (congrArg Prod.fst h).symm, fun h => hu31 (congrArg Prod.fst h).symm⟩,
          fun h => hu23 (congrArg Prod.fst h)⟩
      · intro e1 h1 e2 h2 heq
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl
        · exact hu1s (congrArg Prod.fst heq)
        · exact hu2s (congrArg Prod.fst heq)
        · exact hu3s (congrArg Prod.fst heq)
    let G : Finset (Fin 4 × Fin 8) := ord.toFinset
    have hord_iff : ∀ e, e ∈ G ↔ e ∈ ord := fun e => List.mem_toFinset
    have hs_ncstar : c_star ∉ S_0 i_s := fun h => by
      have : i_s ∈ A := mem_filter.mpr ⟨mem_univ _, h⟩
      rw [hA_eq] at this; exact (mem_erase.mp this).1 rfl
    obtain ⟨f_col, hfL, hfp⟩ := hpeel G ord hord_nodup hord_iff (fun k hk => by
      intro e prev
      have hlen_ord : ord.length = 3 + sList.length := by simp [ord]; omega
      by_cases hk0 : k = 0
      · subst hk0
        have he : e = (u1, c_af) := rfl
        have hprev0 : prev = ∅ := by simp [prev]
        rw [hprev0, filter_empty, card_empty, he]
        have h1 := hL_af u1 c_af (hA_d2 u1 hu1_c).1 hcaf_nf hcaf_af
        have h2 := hw_le4 c_af hcaf_nc0; omega
      · by_cases hk1 : k = 1
        · subst hk1
          have he : e = (u2, c_star) := rfl
          have hprev1 : prev = {(u1, c_af)} := by simp [prev, ord]
          rw [hprev1, he]; dsimp only
          have hfilt0 : ({(u1, c_af)} : Finset (Fin 4 × Fin 8)).filter (fun e' => e'.1 = u2 ∨ e'.2 = c_star) = ∅ := by
            ext x; simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
            rintro rfl (h | h); exact hu21 h.symm; exact hcaf_ncs h
          rw [hfilt0, card_empty]
          have h2c : c_star ∈ S_0 u2 := (mem_filter.mp hu2A).2
          have hnf := disjoint_left.mp (hSd u2) h2c
          have hL2 := hL_std u2 c_star (fun h => hnf (mem_union_left _ h)) (fun h => hnf (mem_union_right _ h))
            (by rw [hneed u2, if_neg hu2s, (hA_d2 u2 h2c).1])
          omega
        · by_cases hk2 : k = 2
          · subst hk2
            have he : e = (u3, c_star) := rfl
            have hprev2 : prev = {(u1, c_af), (u2, c_star)} := by
              ext x; simp [prev, ord]
            rw [hprev2, he]; dsimp only
            have hle1 : (({(u1, c_af), (u2, c_star)} : Finset (Fin 4 × Fin 8)).filter
                fun e' => e'.1 = u3 ∨ e'.2 = c_star).card ≤ 1 := by
              have hsub : (({(u1, c_af), (u2, c_star)} : Finset (Fin 4 × Fin 8)).filter
                  fun e' => e'.1 = u3 ∨ e'.2 = c_star) ⊆ {(u2, c_star)} := fun x hx => by
                rcases (by simpa using (mem_filter.mp hx).1 : x = (u1, c_af) ∨ x = (u2, c_star)) with rfl | rfl
                · exfalso; rcases (mem_filter.mp hx).2 with h | h; exact hu31 h.symm; exact hcaf_ncs h
                · exact mem_singleton_self _
              exact (card_le_card hsub).trans (by simp)
            have h3c : c_star ∈ S_0 u3 := (mem_filter.mp hu3A).2
            have hnf := disjoint_left.mp (hSd u3) h3c
            have hL3 := hL_std u3 c_star (fun h => hnf (mem_union_left _ h)) (fun h => hnf (mem_union_right _ h))
              (by rw [hneed u3, if_neg hu3s, (hA_d2 u3 h3c).1])
            omega
          · have hkge3 : 3 ≤ k := by omega
            have hj_lt : k - 3 < sList.length := by omega
            let cs := sList[k - 3]'hj_lt
            have he_eq : e = (i_s, cs) := by
              dsimp only [e, ord, cs]
              rw [List.getElem_append_right (by simp; omega)]
              simp [List.getElem_map]
            have hcs_S : cs ∈ S_0 i_s := (hsList_mem cs).mp (List.getElem_mem hj_lt)
            have hcs_ncs : cs ≠ c_star := fun h => hs_ncstar (h ▸ hcs_S)
            have hnf := disjoint_left.mp (hSd i_s) hcs_S
            have hns_pos : 1 ≤ need i_s := by
              have := card_pos.mpr ⟨cs, hcs_S⟩; rw [hSc i_s] at this; exact this
            have hLs := hL_std i_s cs (fun h => hnf (mem_union_left _ h)) (fun h => hnf (mem_union_right _ h)) hns_pos
            by_cases hk3 : k = 3
            · have hprev3 : prev = {(u1, c_af), (u2, c_star), (u3, c_star)} := by
                ext x; simp [prev, ord, hk3]
              rw [he_eq, hprev3]; dsimp only
              by_cases hcs_af : cs = c_af
              · have hwcs : w cs ≤ 4 := hw_le4 cs (hcs_af ▸ hcaf_nc0)
                have hle1 : (({(u1, c_af), (u2, c_star), (u3, c_star)} : Finset (Fin 4 × Fin 8)).filter
                    fun e' => e'.1 = i_s ∨ e'.2 = cs).card ≤ 1 := by
                  have hsub : (({(u1, c_af), (u2, c_star), (u3, c_star)} : Finset (Fin 4 × Fin 8)).filter
                      fun e' => e'.1 = i_s ∨ e'.2 = cs) ⊆ {(u1, c_af)} := fun x hx => by
                    rcases (by simpa using (mem_filter.mp hx).1 : x = (u1, c_af) ∨ x = (u2, c_star) ∨ x = (u3, c_star)) with rfl | rfl | rfl
                    · exact mem_singleton_self _
                    · exfalso; rcases (mem_filter.mp hx).2 with h | h; exact hu2s h; exact hcs_ncs h.symm
                    · exfalso; rcases (mem_filter.mp hx).2 with h | h; exact hu3s h; exact hcs_ncs h.symm
                  exact (card_le_card hsub).trans (by simp)
                omega
              · have h0 : (({(u1, c_af), (u2, c_star), (u3, c_star)} : Finset (Fin 4 × Fin 8)).filter
                    fun e' => e'.1 = i_s ∨ e'.2 = cs) = ∅ := by
                  ext x; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
                  rintro (rfl | rfl | rfl) (h | h)
                  · exact hu1s h
                  · exact hcs_af h.symm
                  · exact hu2s h
                  · exact hcs_ncs h.symm
                  · exact hu3s h
                  · exact hcs_ncs h.symm
                rw [h0, card_empty]
                have hwcs : w cs ≤ 5 := by by_cases h : cs = c0; rw [h]; exact hw_c0; have := hw_le4 cs h; omega
                omega
            · have hk4 : k = 4 := by omega
              have hsl2 : sList.length = 2 := by omega
              have hsc2 : (S_0 i_s).card = 2 := by
                have h1 : sList.length = (S_0 i_s).card := by
                  rw [← List.toFinset_card_of_nodup hsList_nodup]
                  congr 1; ext c; rw [List.mem_toFinset, hsList_mem]
                omega
              have hds0 : dExtF i_s = 0 := by
                have := hSc i_s; rw [hneed i_s, if_pos rfl] at this; omega
              have hcs1 : cs = sList[1]'(by omega) := by dsimp only [cs]; congr 1; omega
              have hcs_nc0 : cs ≠ c0 := by
                intro heq
                have hc0S : c0 ∈ S_0 i_s := heq ▸ hcs_S
                have hs0 : sList[0]'(by omega) = c0 := by simp [sList, hc0S]
                have h10 : 1 = 0 := hsList_nodup.getElem_inj_iff.mp (hcs1.symm.trans (heq.trans hs0.symm))
                omega
              have hwcs : w cs ≤ 4 := hw_le4 cs hcs_nc0
              have hle2 : (prev.filter fun e' => e'.1 = i_s ∨ e'.2 = cs).card ≤ 2 := by
                have hsub : (prev.filter fun e' => e'.1 = i_s ∨ e'.2 = cs) ⊆ {(u1, c_af), (i_s, sList[0]'(by omega))} := fun x hx => by
                  have hxp : x ∈ ord.take 4 := List.mem_toFinset.mp (by simpa [prev, hk4] using (mem_filter.mp hx).1)
                  obtain ⟨a, tl, hs_eq⟩ := List.exists_cons_of_ne_nil (show sList ≠ [] by intro h; rw [h] at hsl2; simp at hsl2)
                  have ha0 : sList[0]'(by omega) = a := by simp [hs_eq]
                  have h4eq : ord.take 4 = [(u1, c_af), (u2, c_star), (u3, c_star), (i_s, a)] := by
                    simp [ord, hs_eq]
                  rw [h4eq] at hxp
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
                  rcases hxp with rfl | rfl | rfl | rfl
                  · exact mem_insert_self _ _
                  · exfalso; rcases (mem_filter.mp hx).2 with h | h; exact hu2s h; exact hcs_ncs h.symm
                  · exfalso; rcases (mem_filter.mp hx).2 with h | h; exact hu3s h; exact hcs_ncs h.symm
                  · rw [ha0]; exact mem_insert_of_mem (mem_singleton_self _)
                exact (card_le_card hsub).trans card_le_two
              rw [he_eq]; dsimp only; rw [hds0] at hLs; omega)
    refine ⟨G, f_col, ?_, ?_, hfL, hfp⟩
    · intro e he
      rw [hord_iff] at he; dsimp only [ord] at he
      rcases List.mem_append.mp he with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl
        · exact hcaf_nf
        · exact fun h => disjoint_left.mp (hSd u2) (mem_filter.mp hu2A).2 (mem_union_left _ h)
        · exact fun h => disjoint_left.mp (hSd u3) (mem_filter.mp hu3A).2 (mem_union_left _ h)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
        exact fun h => disjoint_left.mp (hSd i_s) ((hsList_mem c).mp hc) (mem_union_left _ h)
    · intro i
      have hne_i : i = u1 ∨ i = u2 ∨ i = u3 ∨ i = i_s := by
        by_cases hs : i = i_s; exact Or.inr (Or.inr (Or.inr hs))
        have hiA : i ∈ A := hA_eq ▸ mem_erase.mpr ⟨hs, mem_univ i⟩
        by_cases h1 : i = u1; exact Or.inl h1
        have hi23 : i ∈ A.erase u1 := mem_erase.mpr ⟨h1, hiA⟩
        rw [hA2_eq] at hi23
        rcases (by simpa using hi23 : i = u2 ∨ i = u3) with h2 | h3
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      rcases hne_i with hi | hi | hi | hi
      · rw [hi]
        have heq : G.filter (fun e => e.1 = u1) = {(u1, c_af)} := by
          ext x; simp only [mem_filter, hord_iff, ord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl | rfl) | ⟨c, _, rfl⟩, hx1⟩
            · rfl
            · exact absurd hx1 hu21
            · exact absurd hx1 hu31
            · exact absurd hx1 hu1s.symm
          · rintro rfl; exact ⟨Or.inl (Or.inl rfl), rfl⟩
        rw [heq, card_singleton, hneed u1, if_neg hu1s, (hA_d2 u1 hu1_c).1]
      · rw [hi]
        have heq : G.filter (fun e => e.1 = u2) = {(u2, c_star)} := by
          ext x; simp only [mem_filter, hord_iff, ord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl | rfl) | ⟨c, _, rfl⟩, hx1⟩
            · exact absurd hx1.symm hu21
            · rfl
            · exact absurd hx1.symm hu23
            · exact absurd hx1 hu2s.symm
          · rintro rfl; exact ⟨Or.inl (Or.inr (Or.inl rfl)), rfl⟩
        rw [heq, card_singleton, hneed u2, if_neg hu2s, (hA_d2 u2 (mem_filter.mp hu2A).2).1]
      · rw [hi]
        have heq : G.filter (fun e => e.1 = u3) = {(u3, c_star)} := by
          ext x; simp only [mem_filter, hord_iff, ord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl | rfl) | ⟨c, _, rfl⟩, hx1⟩
            · exact absurd hx1.symm hu31
            · exact absurd hx1 hu23
            · rfl
            · exact absurd hx1 hu3s.symm
          · rintro rfl; exact ⟨Or.inl (Or.inr (Or.inr rfl)), rfl⟩
        rw [heq, card_singleton, hneed u3, if_neg hu3s, (hA_d2 u3 (mem_filter.mp hu3A).2).1]
      · rw [hi]
        have heq : G.filter (fun e => e.1 = i_s) = (S_0 i_s).image fun c => (i_s, c) := by
          ext x; simp only [mem_filter, hord_iff, ord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, mem_image]
          constructor
          · rintro ⟨(rfl | rfl | rfl) | ⟨c, hc, rfl⟩, hx1⟩
            · exact absurd hx1 hu1s
            · exact absurd hx1 hu2s
            · exact absurd hx1 hu3s
            · exact ⟨c, (hsList_mem c).mp hc, rfl⟩
          · rintro ⟨c, hc, rfl⟩; exact ⟨Or.inr ⟨c, (hsList_mem c).mpr hc, rfl⟩, rfl⟩
        rw [heq, card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.snd h), hSc i_s]
  · -- Case 2: w c_star = 5 (so c_star = c0!), |A| = 2, A = {u1, u2}, W \ A = {u3, i_s}!
    have hw5 : w c_star = 5 := by omega
    have hcs_c0 : c_star = c0 := by by_contra hne; have := hw_le4 c_star hne; omega
    have hA2 : A.card = 2 := by omega
    obtain ⟨u1, u2, hu12, hA_eq⟩ := card_eq_two.mp hA2
    have hu1A : u1 ∈ A := hA_eq.symm ▸ mem_insert_self _ _
    have hu2A : u2 ∈ A := hA_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hu1_c : c_star ∈ S_0 u1 := (mem_filter.mp hu1A).2
    have hu2_c : c_star ∈ S_0 u2 := (mem_filter.mp hu2A).2
    have hu1s : u1 ≠ i_s := (hA_d2 u1 hu1_c).2
    have hu2s : u2 ≠ i_s := (hA_d2 u2 hu2_c).2
    -- Unique 4th vertex u3 ∈ univ \ (A ∪ {i_s})!
    have hrem1 : ((Finset.univ \ A).erase i_s).card = 1 := by
      have his_nA : i_s ∉ A := fun h => (hA_d2 i_s (mem_filter.mp h).2).2 rfl
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, his_nA⟩), card_sdiff_of_subset (subset_univ A),
        card_univ, Fintype.card_fin, hA2]
    obtain ⟨u3, hu3_eq⟩ := card_eq_one.mp hrem1
    have hu3_mem : u3 ∈ (Finset.univ \ A).erase i_s := hu3_eq.symm ▸ mem_singleton_self u3
    have hu3s : u3 ≠ i_s := (mem_erase.mp hu3_mem).1
    have hu3nA : u3 ∉ A := (mem_sdiff.mp (mem_of_mem_erase hu3_mem)).2
    have hu31 : u3 ≠ u1 := fun h => hu3nA (h ▸ hu1A)
    have hu32 : u3 ≠ u2 := fun h => hu3nA (h ▸ hu2A)
    have hds_ge1 : 1 ≤ dExtF i_s := (hw5_hit hw5 i_s (fun h => hu1s (by
      have hisA : i_s ∈ A := mem_filter.mpr ⟨mem_univ _, h⟩; exact absurd rfl (hA_d2 i_s h).2))).1
    have hdu3_ge1 : 1 ≤ dExtF u3 := (hw5_hit hw5 u3 (fun h => hu3nA (mem_filter.mpr ⟨mem_univ _, h⟩))).1
    have hS_s_le1 : (S_0 i_s).card ≤ 1 := by rw [hSc i_s, hneed i_s, if_pos rfl]; omega
    have hS_u3_le2 : (S_0 u3).card ≤ 2 := by rw [hSc u3, hneed u3, if_neg hu3s]; omega
    -- Pick c_af ∈ af u1 \ forbid8 u1 with c_af ∉ S_0 i_s! (Exists since |af u1 \ forbid8 u1| ≥ 2 and |S_0 i_s| ≤ 1!)
    have hex_caf : ∃ c_af ∈ af u1 \ forbid8 u1, c_af ∉ S_0 i_s := by
      have h2 := hA_af2 u1 hu1_c
      by_contra hall; push Not at hall
      have := card_le_card (show af u1 \ forbid8 u1 ⊆ S_0 i_s from hall); omega
    obtain ⟨c_af, hcaf_mem, hcaf_ns⟩ := hex_caf
    have hcaf_af : c_af ∈ af u1 := (mem_sdiff.mp hcaf_mem).1
    have hcaf_nf : c_af ∉ forbid8 u1 := (mem_sdiff.mp hcaf_mem).2
    have hcaf_ncs : c_af ≠ c_star := fun h => hA_af_nc u1 hu1_c (h ▸ hcaf_af)
    have hcaf_nc0 : c_af ≠ c0 := hcs_c0 ▸ hcaf_ncs
    -- Order u3's colors with c_af first (if present)!
    let u3List : List (Fin 8) :=
      if h : c_af ∈ S_0 u3 then c_af :: ((S_0 u3).erase c_af).toList else (S_0 u3).toList
    have hu3L_nodup : u3List.Nodup := by
      dsimp only [u3List]; split_ifs with h
      · rw [List.nodup_cons]; exact ⟨by simp, Finset.nodup_toList _⟩
      · exact Finset.nodup_toList _
    have hu3L_mem : ∀ c : Fin 8, c ∈ u3List ↔ c ∈ S_0 u3 := fun c => by
      dsimp only [u3List]; split_ifs with h
      · simp only [List.mem_cons, mem_toList, mem_erase]; by_cases hc : c = c_af; subst hc; simp [h]; simp [hc]
      · exact mem_toList
    have hu3L_len : u3List.length = (S_0 u3).card := by
      rw [← List.toFinset_card_of_nodup hu3L_nodup]; congr 1; ext c; rw [List.mem_toFinset, hu3L_mem]
    let sList : List (Fin 8) := (S_0 i_s).toList
    have hsL_nodup : sList.Nodup := Finset.nodup_toList _
    have hsL_mem : ∀ c : Fin 8, c ∈ sList ↔ c ∈ S_0 i_s := fun c => mem_toList
    have hsL_len : sList.length = (S_0 i_s).card := length_toList _
    let ord : List (Fin 4 × Fin 8) :=
      [(u1, c_af), (u2, c_star)] ++ u3List.map (fun c => (u3, c)) ++ sList.map (fun c => (i_s, c))
    have hord_nodup : ord.Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, hu3L_nodup.map (fun _ _ h => congrArg Prod.snd h), ?_⟩,
        hsL_nodup.map (fun _ _ h => congrArg Prod.snd h), ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
        exact fun h => hu12 (congrArg Prod.fst h)
      · intro e1 h1 e2 h2 heq
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · exact hu31 (congrArg Prod.fst heq).symm
        · exact hu32 (congrArg Prod.fst heq).symm
      · intro e1 h1 e2 h2 heq
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp h2
        rcases List.mem_append.mp h1 with h1a | h1b
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1a
          rcases h1a with rfl | rfl
          · exact hu1s (congrArg Prod.fst heq)
          · exact hu2s (congrArg Prod.fst heq)
        · obtain ⟨c', _, rfl⟩ := List.mem_map.mp h1b
          exact hu3s (congrArg Prod.fst heq)
    let G : Finset (Fin 4 × Fin 8) := ord.toFinset
    have hord_iff : ∀ e, e ∈ G ↔ e ∈ ord := fun e => List.mem_toFinset
    have hu3_ncstar : c_star ∉ S_0 u3 := fun h => hu3nA (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hs_ncstar : c_star ∉ S_0 i_s := fun h => (hA_d2 i_s h).2 rfl
    obtain ⟨f_col, hfL, hfp⟩ := hpeel G ord hord_nodup hord_iff (fun k hk => by
      intro e prev
      have hord_eq : ord = [(u1, c_af), (u2, c_star)] ++ (u3List.map (fun c => (u3, c)) ++ sList.map (fun c => (i_s, c))) := by
        simp [ord, List.append_assoc]
      have hlen_ord : ord.length = 2 + u3List.length + sList.length := by simp [ord]; omega
      by_cases hk0 : k = 0
      · subst hk0
        have he : e = (u1, c_af) := by simp [e, ord]
        have hprev0 : prev = ∅ := by simp [prev]
        rw [hprev0, filter_empty, card_empty, he]
        have h1 := hL_af u1 c_af (hA_d2 u1 hu1_c).1 hcaf_nf hcaf_af
        have h2 := hw_le4 c_af hcaf_nc0; omega
      · by_cases hk1 : k = 1
        · subst hk1
          have he : e = (u2, c_star) := by simp [e, ord]
          have hprev1 : prev = {(u1, c_af)} := by simp [prev, ord]
          rw [hprev1, he]; dsimp only
          have h0 : ({(u1, c_af)} : Finset (Fin 4 × Fin 8)).filter (fun e' => e'.1 = u2 ∨ e'.2 = c_star) = ∅ := by
            ext x; simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
            rintro rfl (h | h); exact hu12 h; exact hcaf_ncs h
          rw [h0, card_empty]
          have hnf := disjoint_left.mp (hSd u2) hu2_c
          have hL2 := hL_std u2 c_star (fun h => hnf (mem_union_left _ h)) (fun h => hnf (mem_union_right _ h))
            (by rw [hneed u2, if_neg hu2s, (hA_d2 u2 hu2_c).1])
          omega
        · by_cases hku3 : k < 2 + u3List.length
          · let c3 := u3List[k - 2]'(by omega)
            have he_eq : e = (u3, c3) := by
              dsimp only [e, ord, c3]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp [List.getElem_map]
            have hc3S : c3 ∈ S_0 u3 := (hu3L_mem c3).mp (List.getElem_mem _)
            have hc3_ncs : c3 ≠ c_star := fun h => hu3_ncstar (h ▸ hc3S)
            have hc3_nc0 : c3 ≠ c0 := hcs_c0 ▸ hc3_ncs
            have hnf := disjoint_left.mp (hSd u3) hc3S
            have hnu3_pos : 1 ≤ need u3 := by have := card_pos.mpr ⟨c3, hc3S⟩; rw [hSc u3] at this; exact this
            have hL3 := hL_std u3 c3 (fun h => hnf (mem_union_left _ h)) (fun h => hnf (mem_union_right _ h)) hnu3_pos
            have hw3 := hw_le4 c3 hc3_nc0
            by_cases hk2 : k = 2
            · have hprev2 : prev = {(u1, c_af), (u2, c_star)} := by
                ext x; simp [prev, ord, hk2]
              rw [he_eq, hprev2]; dsimp only
              have hle1 : (({(u1, c_af), (u2, c_star)} : Finset (Fin 4 × Fin 8)).filter
                  fun e' => e'.1 = u3 ∨ e'.2 = c3).card ≤ 1 := by
                have hsub : (({(u1, c_af), (u2, c_star)} : Finset (Fin 4 × Fin 8)).filter
                    fun e' => e'.1 = u3 ∨ e'.2 = c3) ⊆ {(u1, c_af)} := fun x hx => by
                  rcases (by simpa using (mem_filter.mp hx).1 : x = (u1, c_af) ∨ x = (u2, c_star)) with rfl | rfl
                  · exact mem_singleton_self _
                  · exfalso; rcases (mem_filter.mp hx).2 with h | h; exact hu32 h.symm; exact hc3_ncs h.symm
                exact (card_le_card hsub).trans (by simp)
              omega
            · have hk3 : k = 3 := by omega
              have hc3_1 : c3 = u3List[1]'(by omega) := by dsimp only [c3]; congr 1; omega
              have hc3_naf : c3 ≠ c_af := by
                intro heq
                have hcaf_in : c_af ∈ S_0 u3 := heq ▸ hc3S
                have h0 : u3List[0]'(by omega) = c_af := by simp [u3List, hcaf_in]
                have h10 : 1 = 0 := hu3L_nodup.getElem_inj_iff.mp (hc3_1.symm.trans (heq.trans h0.symm))
                omega
              have hle1 : (prev.filter fun e' => e'.1 = u3 ∨ e'.2 = c3).card ≤ 1 := by
                have hsub : (prev.filter fun e' => e'.1 = u3 ∨ e'.2 = c3) ⊆ {(u3, u3List[0]'(by omega))} := fun x hx => by
                  have hxp : x ∈ ord.take 3 := List.mem_toFinset.mp (by simpa [prev, hk3] using (mem_filter.mp hx).1)
                  obtain ⟨a, tl, hu_eq⟩ := List.exists_cons_of_ne_nil (show u3List ≠ [] by intro h; rw [h] at hku3; simp at hku3; omega)
                  have ha0 : u3List[0]'(by omega) = a := by simp [hu_eq]
                  have h3eq : ord.take 3 = [(u1, c_af), (u2, c_star), (u3, a)] := by
                    simp [ord, hu_eq]
                  rw [h3eq] at hxp
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
                  rcases hxp with rfl | rfl | rfl
                  · exfalso; rcases (mem_filter.mp hx).2 with h | h; exact hu31 h.symm; exact hc3_naf h.symm
                  · exfalso; rcases (mem_filter.mp hx).2 with h | h; exact hu32 h.symm; exact hc3_ncs h.symm
                  · rw [ha0]; exact mem_singleton_self _
                exact (card_le_card hsub).trans (by simp)
              rw [he_eq]; dsimp only; omega
          · have hks : k = 2 + u3List.length := by omega
            have hsl1 : sList.length = 1 := by omega
            let cs := sList[0]'(by omega)
            have he_eq : e = (i_s, cs) := by
              dsimp only [e, ord, cs]
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.getElem_map, List.length_append, List.length_cons, List.length_nil, List.length_map, hks]
              congr 2; omega
            have hcsS : cs ∈ S_0 i_s := (hsL_mem cs).mp (List.getElem_mem _)
            have hcs_ncs : cs ≠ c_star := fun h => hs_ncstar (h ▸ hcsS)
            have hcs_nc0 : cs ≠ c0 := hcs_c0 ▸ hcs_ncs
            have hcs_naf : cs ≠ c_af := fun h => hcaf_ns (h ▸ hcsS)
            have hnf := disjoint_left.mp (hSd i_s) hcsS
            have hns_pos : 1 ≤ need i_s := by have := card_pos.mpr ⟨cs, hcsS⟩; rw [hSc i_s] at this; exact this
            have hLs := hL_std i_s cs (fun h => hnf (mem_union_left _ h)) (fun h => hnf (mem_union_right _ h)) hns_pos
            have hws := hw_le4 cs hcs_nc0
            have hle1 : (prev.filter fun e' => e'.1 = i_s ∨ e'.2 = cs).card ≤ 1 := by
              have hsub : (prev.filter fun e' => e'.1 = i_s ∨ e'.2 = cs) ⊆ {(u3, cs)} := fun x hx => by
                have hxp : x ∈ ord.take (2 + u3List.length) :=
                  List.mem_toFinset.mp (by simpa [prev, hks] using (mem_filter.mp hx).1)
                have hteq : ord.take (2 + u3List.length) = [(u1, c_af), (u2, c_star)] ++ u3List.map (fun c => (u3, c)) := by
                  dsimp only [ord]; rw [List.take_left' (by simp; omega)]
                rw [hteq] at hxp
                rcases List.mem_append.mp hxp with h1 | h2
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                  rcases h1 with rfl | rfl
                  · exfalso; rcases (mem_filter.mp hx).2 with h | h; exact hu1s h; exact hcs_naf h.symm
                  · exfalso; rcases (mem_filter.mp hx).2 with h | h; exact hu2s h; exact hcs_ncs h.symm
                · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h2
                  rcases (mem_filter.mp hx).2 with h | h
                  · exact absurd h hu3s
                  · dsimp only at h; rw [h]; exact mem_singleton_self _
              exact (card_le_card hsub).trans (by simp)
            rw [he_eq]; dsimp only; omega)
    refine ⟨G, f_col, ?_, ?_, hfL, hfp⟩
    · intro e he
      rw [hord_iff] at he; dsimp only [ord] at he
      rcases List.mem_append.mp he with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact hcaf_nf
          · exact fun h => disjoint_left.mp (hSd u2) hu2_c (mem_union_left _ h)
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
          exact fun h => disjoint_left.mp (hSd u3) ((hu3L_mem c).mp hc) (mem_union_left _ h)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h3
        exact fun h => disjoint_left.mp (hSd i_s) ((hsL_mem c).mp hc) (mem_union_left _ h)
    · intro i
      have hne_i : i = u1 ∨ i = u2 ∨ i = u3 ∨ i = i_s := by
        by_cases hA : i ∈ A
        · rw [hA_eq] at hA; rcases (by simpa using hA : i = u1 ∨ i = u2) with h1 | h2
          exact Or.inl h1; exact Or.inr (Or.inl h2)
        · by_cases hs : i = i_s; exact Or.inr (Or.inr (Or.inr hs))
          have hm : i ∈ (Finset.univ \ A).erase i_s := mem_erase.mpr ⟨hs, mem_sdiff.mpr ⟨mem_univ _, hA⟩⟩
          rw [hu3_eq] at hm; exact Or.inr (Or.inr (Or.inl (mem_singleton.mp hm)))
      rcases hne_i with hi | hi | hi | hi
      · rw [hi]
        have heq : G.filter (fun e => e.1 = u1) = {(u1, c_af)} := by
          ext x; simp only [mem_filter, hord_iff, ord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, mem_singleton]
          constructor
          · rintro ⟨((rfl | rfl) | ⟨c, _, rfl⟩) | ⟨c, _, rfl⟩, hx1⟩
            · rfl
            · exact absurd hx1 hu12.symm
            · exact absurd hx1 hu31
            · exact absurd hx1 hu1s.symm
          · rintro rfl; exact ⟨Or.inl (Or.inl (Or.inl rfl)), rfl⟩
        rw [heq, card_singleton, hneed u1, if_neg hu1s, (hA_d2 u1 hu1_c).1]
      · rw [hi]
        have heq : G.filter (fun e => e.1 = u2) = {(u2, c_star)} := by
          ext x; simp only [mem_filter, hord_iff, ord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, mem_singleton]
          constructor
          · rintro ⟨((rfl | rfl) | ⟨c, _, rfl⟩) | ⟨c, _, rfl⟩, hx1⟩
            · exact absurd hx1 hu12
            · rfl
            · exact absurd hx1 hu32
            · exact absurd hx1 hu2s.symm
          · rintro rfl; exact ⟨Or.inl (Or.inl (Or.inr rfl)), rfl⟩
        rw [heq, card_singleton, hneed u2, if_neg hu2s, (hA_d2 u2 hu2_c).1]
      · rw [hi]
        have heq : G.filter (fun e => e.1 = u3) = (S_0 u3).image fun c => (u3, c) := by
          ext x; simp only [mem_filter, hord_iff, ord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, mem_image]
          constructor
          · rintro ⟨((rfl | rfl) | ⟨c, hc, rfl⟩) | ⟨c, _, rfl⟩, hx1⟩
            · exact absurd hx1 hu31.symm
            · exact absurd hx1 hu32.symm
            · exact ⟨c, (hu3L_mem c).mp hc, rfl⟩
            · exact absurd hx1 hu3s.symm
          · rintro ⟨c, hc, rfl⟩; exact ⟨Or.inl (Or.inr ⟨c, (hu3L_mem c).mpr hc, rfl⟩), rfl⟩
        rw [heq, card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.snd h), hSc u3]
      · rw [hi]
        have heq : G.filter (fun e => e.1 = i_s) = (S_0 i_s).image fun c => (i_s, c) := by
          ext x; simp only [mem_filter, hord_iff, ord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, mem_image]
          constructor
          · rintro ⟨((rfl | rfl) | ⟨c, _, rfl⟩) | ⟨c, hc, rfl⟩, hx1⟩
            · exact absurd hx1 hu1s
            · exact absurd hx1 hu2s
            · exact absurd hx1 hu3s
            · exact ⟨c, (hsL_mem c).mp hc, rfl⟩
          · rintro ⟨c, hc, rfl⟩; exact ⟨Or.inr ⟨c, (hsL_mem c).mpr hc, rfl⟩, rfl⟩
        rw [heq, card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.snd h), hSc i_s]

lemma sq_step_lt (a b : ℕ) (h : b + 2 ≤ a) : (a - 1) ^ 2 + (b + 1) ^ 2 < a ^ 2 + b ^ 2 := by
  cases a with
  | zero => omega
  | succ a' => simp only [Nat.add_sub_cancel]; nlinarith

lemma sq_step_eq (a b : ℕ) (h : b + 1 = a) : (a - 1) ^ 2 + (b + 1) ^ 2 = a ^ 2 + b ^ 2 := by
  cases a with
  | zero => omega
  | succ a' => simp only [Nat.add_sub_cancel]; nlinarith

/-- Helper: in `k_4 = 1` or `k_4 = 2`, bound the number of `ExtF` blocks avoiding `A ⊆ W`
by `((W \ A) ∪ (Q \ W)).card.choose 2` (and `≤ 6`). -/
lemma k8_extF_avoid_card_le (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card) (hC7 : C.card = 7)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (W A : Block13)
    (_hWQ : W ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3))
    (_hAW : A ⊆ W) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    let Q := Finset.univ \ F
    let L3 := L.filter fun b => 3 ≤ b.card
    let Ext := L3 \ C
    let ExtF_av := Ext.filter fun D => ¬ D ⊆ Q ∧ Disjoint D A
    ExtF_av.card ≤ min 6 (((Q \ A).card * ((Q \ A).card - 1)) / 2) := by
  intro F Q L3 Ext ExtF_av
  have hExt_le6 : Ext.card ≤ 6 := by rw [card_sdiff_of_subset hCL, hC7]; omega
  refine le_min ((card_le_card (filter_subset _ _)).trans hExt_le6) ?_
  have hpair_ex : ∀ D ∈ ExtF_av, ∃ p ∈ (Q \ A).powersetCard 2, p ⊆ D := fun D hD => by
    have hDE := (mem_filter.mp hD).1
    have hDdj := (mem_filter.mp hD).2.2
    have hDL3 := (mem_sdiff.mp hDE).1; have hDnC := (mem_sdiff.mp hDE).2
    have hD3 := (mem_filter.mp hDL3).2
    have hDF1' : (D ∩ F).card ≤ 1 := hDF1 D hDL3 hDnC
    have hdj : Disjoint (D ∩ Q) (D ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (D ∩ Q) ∪ (D ∩ F) = D := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    have hDQ_ge2 : 2 ≤ (D ∩ Q).card := by
      have := card_union_of_disjoint hdj; rw [hun] at this; omega
    obtain ⟨p, hp_sub, hp2⟩ := exists_subset_card_eq hDQ_ge2
    refine ⟨p, mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp (hp_sub hx)).2,
      fun hxA => disjoint_left.mp hDdj (mem_inter.mp (hp_sub hx)).1 hxA⟩, hp2⟩,
      fun x hx => (mem_inter.mp (hp_sub hx)).1⟩
  choose pf hpf_mem hpf_sub using hpair_ex
  have hinj : Set.InjOn (fun D : ↑ExtF_av => pf D.1 D.2) (ExtF_av.attach : Set _) := fun D1 _ D2 _ heq => by
    dsimp only at heq
    by_contra hne
    have hD12 : D1.1 ≠ D2.1 := fun h => hne (Subtype.ext h)
    have h1L := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp D1.2).1).1).1
    have h2L := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp D2.2).1).1).1
    have hp_sub12 : pf D1.1 D1.2 ⊆ D1.1 ∩ D2.1 :=
      subset_inter (hpf_sub D1.1 D1.2) (by rw [heq]; exact hpf_sub D2.1 D2.2)
    have h2 : (pf D1.1 D1.2).card = 2 := (mem_powersetCard.mp (hpf_mem D1.1 D1.2)).2
    have hle := (card_le_card hp_sub12).trans (hlin D1.1 h1L D2.1 h2L hD12)
    omega
  have himg_sub : (ExtF_av.attach.image fun D => pf D.1 D.2) ⊆ (Q \ A).powersetCard 2 :=
    image_subset_iff.mpr fun D _ => hpf_mem D.1 D.2
  have hcard : ExtF_av.card ≤ ((Q \ A).powersetCard 2).card := by
    calc ExtF_av.card = ExtF_av.attach.card := (card_attach).symm
      _ = (ExtF_av.attach.image fun D => pf D.1 D.2).card := (card_image_of_injOn hinj).symm
      _ ≤ ((Q \ A).powersetCard 2).card := card_le_card himg_sub
  rw [card_powersetCard, Nat.choose_two_right] at hcard
  exact hcard

set_option maxHeartbeats 2400000 in
/-- Standalone aggregate-count `hcut` application helper for `k8_build_MQF`. -/
lemma k8_hcut_apply_aux (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (b₂ : Block13)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card) (hC7 : C.card = 7)
    (F Q : Block13)
    (hF_def : F = Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)
    (hQ_def : Q = Finset.univ \ F)
    (hF7 : F.card = 7)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C → (D ∩ F).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hf : Bool) (c0 : Fin 8)
    (hhf_k1 : b₂ ∉ C → hf = false)
    (w : Fin 8 → ℕ)
    (hw7 : w ⟨7, by omega⟩ = 0)
    (hw_eq : ∀ c : Fin 8, c.1 < 7 →
      w c = 3 + (((L.filter fun b => 3 ≤ b.card) \ C).filter fun D =>
        ¬ D ⊆ Q ∧ ∃ hD : D ∈ L.filter fun b => 3 ≤ b.card, Fin.castSucc (c3 ⟨D, hD⟩) = c).card)
    (hw_le4 : ∀ c : Fin 8, c ≠ c0 → w c ≤ 4)
    (hw_c0_if : w c0 ≤ if hf = true then 5 else 4)
    (hw_c0 : w c0 ≤ 5)
    (hhf_true : hf = true → b₂ ∈ C ∧ c0.1 < 7)
    (W : Block13) (hW_subQ : W ⊆ Q)
    (m : ℕ) (hm_def : m = if b₂ ∈ C then 4 else 5) (hWm : W.card = m)
    (eW : Fin m ≃ ↑W)
    (hb2W_ge2 : b₂ ∉ C → 2 ≤ (b₂ ∩ W).card ∧ (W \ b₂).Nonempty)
    (s : Fin 13) (hsW : s ∈ W) (hs_nb2 : b₂ ∉ C → s ∉ b₂)
    (dExtF : Fin 13 → ℕ)
    (hdExtF_def : ∀ u, dExtF u = (((L.filter fun b => 3 ≤ b.card) \ C).filter fun b => u ∈ b ∧ ¬ b ⊆ Q).card)
    (hs_min : ∀ u ∈ (if b₂ ∈ C then W else W \ b₂), dExtF s ≤ dExtF u)
    (i_s : Fin m) (his_val : (eW i_s).1 = s)
    (dF need : Fin m → ℕ)
    (hdF_def : ∀ i, dF i = dExtF (eW i).1)
    (hneed_def : ∀ i, need i = if i = i_s then 2 - dF i else 3 - dF i)
    (forbid8 af : Fin m → Finset (Fin 8))
    (hforbid8_bd : ∀ i : Fin m, (forbid8 i).card + (if b₂ ∉ C ∧ (eW i).1 ∈ b₂ then 1 else 0) ≤ 5 ∧ dF i ≤ 5)
    (haf_le : ∀ i : Fin m, (af i).card ≤ if dF i = 2 ∧ i ≠ i_s then 2 else 0)
    (hforbid8_D : ∀ i : Fin m, ∀ D ∈ L.filter fun b => 3 ≤ b.card,
      (eW i).1 ∈ D → ∀ hD : D ∈ L.filter fun b => 3 ≤ b.card, Fin.castSucc (c3 ⟨D, hD⟩) ∈ forbid8 i)
    (S_0 : Fin m → Finset (Fin 8))
    (hS0_card : ∀ i : Fin m, (S_0 i).card = need i)
    (hS0_disj : ∀ i : Fin m, Disjoint (S_0 i) (forbid8 i ∪ af i))
    (R : Finset (Fin 8)) (hR1 : 1 ≤ R.card) (hR7 : R.card ≤ 7)
    (hcut : ∀ c ∈ R, ∀ i : Fin m, c ∈ S_0 i → ∀ c' ∉ R, c' ∈ S_0 i ∨ c' ∈ forbid8 i ∪ af i)
    (hAne : (Finset.univ.filter fun i : Fin m => (S_0 i ∩ R).Nonempty).Nonempty) :
    let A := Finset.univ.filter fun i : Fin m => (S_0 i ∩ R).Nonempty
    let A0 := A.filter fun i => dF i = 0
    let A1 := A.filter fun i => dF i = 1
    let sumR := ∑ c ∈ R, ((Finset.univ.filter fun i : Fin m => c ∈ S_0 i).card + w c)
    sumR ≤ 7 * R.card ∧
    sumR < 6 * R.card + max 2 (A0.card + 1) ∧
    (A0.card = 0 → 6 * R.card + 1 ≤ sumR → b₂ ∈ C ∧ R.card = 1 ∧ A1.card = 0 ∧ i_s ∉ A) ∧
    sumR ≤ 6 * R.card + 3 ∧
    (6 * R.card + 3 ≤ sumR → A1.card = 0) := by
  intro A A0 A1 sumR
  let L3 := L.filter fun b => 3 ≤ b.card
  let Ext := L3 \ C
  let c8 : ↑L3 → Fin 8 := fun X => Fin.castSucc (c3 X)
  let c7 : Fin 8 := ⟨7, by omega⟩
  let A2 := A.filter fun i => dF i = 2
  let r := R.card
  have hQ6 : Q.card = 6 := by rw [hQ_def, card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  have hExt_le6 : Ext.card ≤ 6 := by rw [card_sdiff_of_subset hCL, hC7]; omega
  have hA_dF : ∀ i ∈ A, dF i ≤ 2 ∧ (i = i_s → dF i ≤ 1) := by
    intro i hi
    have hpos : 1 ≤ need i := by
      rw [← hS0_card i]; exact card_pos.mpr ((mem_filter.mp hi).2.mono inter_subset_left)
    rw [hneed_def i] at hpos
    by_cases h : i = i_s
    · rw [if_pos h] at hpos; exact ⟨by omega, fun _ => by omega⟩
    · rw [if_neg h] at hpos; exact ⟨by omega, fun h' => absurd h' h⟩
  have hdj01 : Disjoint A0 A1 := disjoint_filter.mpr fun _ _ h0 h1 => by omega
  have hdj012 : Disjoint (A0 ∪ A1) A2 := disjoint_left.mpr fun i h1 h2 => by
    rcases mem_union.mp h1 with h | h <;>
      (have := (mem_filter.mp h).2; have := (mem_filter.mp h2).2; omega)
  have hunA : (A0 ∪ A1) ∪ A2 = A := by
    ext i; simp only [A0, A1, A2, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h; have hle := (hA_dF i h).1
      rcases (by omega : dF i = 0 ∨ dF i = 1 ∨ dF i = 2) with h0 | h1 | h2
      · simp [h, h0]
      · simp [h, h1]
      · simp [h, h2]
  have hA_part : A0.card + A1.card + A2.card = A.card := by
    rw [← card_union_of_disjoint hdj01, ← card_union_of_disjoint hdj012, hunA]
  let in_s : ℕ := if i_s ∈ A then 1 else 0
  let sc : ℕ := if i_s ∈ A ∧ dF i_s = 1 then 1 else 0
  let d4v (i : Fin m) : ℕ := if b₂ ∉ C ∧ (eW i).1 ∈ b₂ then 1 else 0
  let sl (i : Fin m) : ℕ := (if i = i_s then 1 else 0) + (if dF i = 1 then 1 else 0) + d4v i
  have hcut_i : ∀ i ∈ A, (S_0 i ∩ R).card + (forbid8 i ∩ R).card + sl i ≤ r := fun i hi => by
    obtain ⟨c_in, hc_in⟩ := (mem_filter.mp hi).2
    have hsub_compl : (Finset.univ \ R) ⊆
        (S_0 i ∩ (Finset.univ \ R)) ∪ ((forbid8 i ∪ af i) ∩ (Finset.univ \ R)) := fun c hc => by
      have hcnR := (mem_sdiff.mp hc).2
      rcases hcut c_in (mem_inter.mp hc_in).2 i (mem_inter.mp hc_in).1 c hcnR with h1 | h2
      · exact mem_union_left _ (mem_inter.mpr ⟨h1, hc⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨h2, hc⟩)
    have hdj_c : Disjoint (S_0 i ∩ (Finset.univ \ R)) ((forbid8 i ∪ af i) ∩ (Finset.univ \ R)) :=
      (hS0_disj i).mono inter_subset_left inter_subset_left
    have h8r : 8 - r ≤ (S_0 i ∩ (Finset.univ \ R)).card + ((forbid8 i ∪ af i) ∩ (Finset.univ \ R)).card := by
      have h1 := card_le_card hsub_compl
      rw [card_union_of_disjoint hdj_c, card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin] at h1
      exact h1
    have hsplitS : (S_0 i ∩ R).card + (S_0 i ∩ (Finset.univ \ R)).card = need i := by
      have hdj : Disjoint (S_0 i ∩ R) (S_0 i ∩ (Finset.univ \ R)) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      have hun : (S_0 i ∩ R) ∪ (S_0 i ∩ (Finset.univ \ R)) = S_0 i := by
        ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ R <;> simp [hx]
      rw [← card_union_of_disjoint hdj, hun]; exact hS0_card i
    have hsplitF : ((forbid8 i ∪ af i) ∩ R).card + ((forbid8 i ∪ af i) ∩ (Finset.univ \ R)).card =
        (forbid8 i ∪ af i).card := by
      have hdj : Disjoint ((forbid8 i ∪ af i) ∩ R) ((forbid8 i ∪ af i) ∩ (Finset.univ \ R)) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      have hun : ((forbid8 i ∪ af i) ∩ R) ∪ ((forbid8 i ∪ af i) ∩ (Finset.univ \ R)) = forbid8 i ∪ af i := by
        ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ R <;> simp [hx]
      rw [← card_union_of_disjoint hdj, hun]
    have hf8_sub : (forbid8 i ∩ R).card ≤ ((forbid8 i ∪ af i) ∩ R).card :=
      card_le_card (inter_subset_inter_right subset_union_left)
    have hfb : (forbid8 i).card + d4v i ≤ 5 := (hforbid8_bd i).1
    have haf : (af i).card ≤ if dF i = 2 ∧ i ≠ i_s then 2 else 0 := haf_le i
    have hfu : (forbid8 i ∪ af i).card ≤ (forbid8 i).card + (af i).card := card_union_le _ _
    have hdF_le := hA_dF i hi
    rw [hneed_def i] at hsplitS
    dsimp only [sl]
    by_cases his : i = i_s
    · rw [if_pos his] at hsplitS ⊢
      rw [if_neg (fun h => h.2 his)] at haf
      have hle1 : dF i ≤ 1 := hdF_le.2 his
      by_cases hd1 : dF i = 1
      · rw [if_pos hd1]; omega
      · rw [if_neg hd1]; omega
    · rw [if_neg his] at hsplitS ⊢
      by_cases hd1 : dF i = 1
      · rw [if_pos hd1]; rw [if_neg (by omega)] at haf; omega
      · rw [if_neg hd1]
        by_cases hd2 : dF i = 2
        · rw [if_pos ⟨hd2, his⟩] at haf; omega
        · rw [if_neg (by omega)] at haf; omega
  have hsl_sum : ∑ i ∈ A, sl i = A1.card + in_s + ∑ i ∈ A, d4v i := by
    dsimp only [sl]
    rw [sum_add_distrib, sum_add_distrib]
    have h1 : ∑ i ∈ A, (if i = i_s then 1 else 0) = in_s := by
      dsimp only [in_s]; by_cases h : i_s ∈ A
      · rw [if_pos h, sum_ite_eq' A i_s (fun _ => 1), if_pos h]
      · rw [if_neg h, sum_ite_eq' A i_s (fun _ => 1), if_neg h]
    have h2 : ∑ i ∈ A, (if dF i = 1 then 1 else 0) = A1.card := by dsimp only [A1]; rw [card_filter]
    rw [h1, h2]; omega
  have hr1_sl : r = 1 → A1.card + in_s + ∑ i ∈ A, d4v i = 0 := fun hr1 => by
    rw [← hsl_sum]; refine sum_eq_zero fun i hi => ?_
    have h1 := hcut_i i hi
    have hpos : 1 ≤ (S_0 i ∩ R).card := card_pos.mpr (mem_filter.mp hi).2
    omega
  have hr2_s1 : r ≤ 2 → in_s = 1 → sc = 1 → False := by
    intro hr2 hins hsc
    have hisA : i_s ∈ A := by by_cases h : i_s ∈ A; exact h; dsimp only [in_s] at hins; rw [if_neg h] at hins; omega
    have hds1 : dF i_s = 1 := by
      by_cases h : dF i_s = 1; exact h; dsimp only [sc] at hsc; rw [if_neg (by tauto)] at hsc; omega
    have h1 := hcut_i i_s hisA
    have hpos : 1 ≤ (S_0 i_s ∩ R).card := card_pos.mpr (mem_filter.mp hisA).2
    dsimp only [sl] at h1; rw [if_pos rfl, if_pos hds1] at h1; omega
  have hsum_a : ∑ c ∈ R, (Finset.univ.filter fun i : Fin m => c ∈ S_0 i).card =
      ∑ i ∈ A, (S_0 i ∩ R).card := by
    have h1 : ∑ c ∈ R, (Finset.univ.filter fun i : Fin m => c ∈ S_0 i).card =
        ∑ i : Fin m, (S_0 i ∩ R).card := by
      simp_rw [card_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have heq : S_0 i ∩ R = R.filter fun c => c ∈ S_0 i := by
        ext c; simp only [mem_inter, mem_filter]; exact and_comm
      rw [heq, card_filter]
    rw [h1, ← sum_subset (subset_univ A) (fun i _ hiA => by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro c hc; exact hiA (mem_filter.mpr ⟨mem_univ i, c, hc⟩))]
  let ExtF_R := Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ ∈ R
  have hsum_w_eq : ∑ c ∈ R, w c =
      3 * (R.filter fun c => c.1 < 7).card + ExtF_R.card := by
    have hsub_R : ∑ c ∈ R, w c = ∑ c ∈ R.filter (fun c => c.1 < 7), w c := by
      rw [← sum_subset (filter_subset _ _) (fun c hc hnc => by
        have hge : ¬ c.1 < 7 := fun h => hnc (mem_filter.mpr ⟨hc, h⟩)
        have heq : c = c7 := Fin.ext (by dsimp only [c7]; have := c.2; omega)
        rw [heq]; exact hw7)]
    rw [hsub_R, sum_congr rfl (fun c hc => hw_eq c (mem_filter.mp hc).2),
      sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hbi : (R.filter fun c => c.1 < 7).biUnion
        (fun c => Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c) = ExtF_R := by
      ext D; simp only [ExtF_R, mem_biUnion, mem_filter]
      constructor
      · rintro ⟨c, ⟨hcR, _⟩, hDE, hnQ, hDL3, hDc⟩; exact ⟨hDE, hnQ, hDL3, hDc ▸ hcR⟩
      · rintro ⟨hDE, hnQ, hDL3, hDcR⟩
        exact ⟨c8 ⟨D, hDL3⟩, ⟨hDcR, (c3 ⟨D, hDL3⟩).2⟩, hDE, hnQ, hDL3, rfl⟩
    have hpw : ((R.filter fun c => c.1 < 7) : Set (Fin 8)).PairwiseDisjoint
        (fun c => Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c) := fun a _ b _ hab =>
      disjoint_left.mpr fun D h1 h2 => by
        obtain ⟨_, _, _, h1c⟩ := mem_filter.mp h1; obtain ⟨_, _, _, h2c⟩ := mem_filter.mp h2
        exact hab (h1c.symm.trans h2c)
    rw [← card_biUnion hpw, hbi]
  have hsum_w : ∑ c ∈ R, w c ≤ 3 * r + ExtF_R.card := by
    have hr7_le : (R.filter fun c => c.1 < 7).card ≤ r := card_le_card (filter_subset _ _)
    omega
  let A_img : Block13 := A.image fun i => (eW i).1
  have hAimg_subW : A_img ⊆ W := image_subset_iff.mpr fun i _ => (eW i).2
  have hAimg_card : A_img.card = A.card := card_image_of_injOn fun a _ b _ h => eW.injective (Subtype.ext h)
  let ExtF_av := Ext.filter fun D => ¬ D ⊆ Q ∧ Disjoint D A_img
  have hExtFR_split : ExtF_R.card ≤ ExtF_av.card + ∑ i ∈ A, (forbid8 i ∩ R).card := by
    let ExtF_hit := ExtF_R.filter fun D => ¬ Disjoint D A_img
    have hsub_u : ExtF_R ⊆ ExtF_av ∪ ExtF_hit := fun D hD => by
      by_cases hdj : Disjoint D A_img
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hD).1, (mem_filter.mp hD).2.1, hdj⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hD, hdj⟩)
    refine (card_le_card hsub_u).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    have hhit_sub : ExtF_hit ⊆ A.biUnion fun i => ExtF_R.filter fun D => (eW i).1 ∈ D := fun D hD => by
      have hDR := (mem_filter.mp hD).1
      have hndj := (mem_filter.mp hD).2
      rw [Finset.not_disjoint_iff] at hndj
      obtain ⟨u, huD, huA⟩ := hndj
      obtain ⟨i, hiA, rfl⟩ := mem_image.mp huA
      exact mem_biUnion.mpr ⟨i, hiA, mem_filter.mpr ⟨hDR, huD⟩⟩
    refine (card_le_card hhit_sub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
    have hinj : Set.InjOn (fun D : ↑(ExtF_R.filter fun D => (eW i).1 ∈ D) =>
        c8 ⟨D.1, (mem_sdiff.mp (mem_filter.mp (mem_filter.mp D.2).1).1).1⟩)
        ((ExtF_R.filter fun D => (eW i).1 ∈ D).attach : Set _) := fun D1 _ D2 _ heq => by
      by_contra hne
      have h12 : D1.1 ≠ D2.1 := fun h => hne (Subtype.ext h)
      exact hc3_prop _ _ (fun h => h12 (Subtype.mk.inj h))
        ⟨(eW i).1, mem_inter.mpr ⟨(mem_filter.mp D1.2).2, (mem_filter.mp D2.2).2⟩⟩
        (Fin.castSucc_injective 7 heq)
    have himg : ((ExtF_R.filter fun D => (eW i).1 ∈ D).attach.image fun D =>
        c8 ⟨D.1, (mem_sdiff.mp (mem_filter.mp (mem_filter.mp D.2).1).1).1⟩) ⊆ forbid8 i ∩ R :=
      image_subset_iff.mpr fun D _ => by
        have hDR := (mem_filter.mp D.2).1; have huD := (mem_filter.mp D.2).2
        obtain ⟨_, _, hDL3, hDcR⟩ := mem_filter.mp hDR
        exact mem_inter.mpr ⟨hforbid8_D i D.1 hDL3 huD hDL3, hDcR⟩
    calc (ExtF_R.filter fun D => (eW i).1 ∈ D).card
        = (ExtF_R.filter fun D => (eW i).1 ∈ D).attach.card := card_attach.symm
      _ = _ := (card_image_of_injOn hinj).symm
      _ ≤ (forbid8 i ∩ R).card := card_le_card himg
  have hF1 : sumR ≤ 3 * r + ExtF_av.card + A.card * r - (A1.card + in_s + ∑ i ∈ A, d4v i) := by
    have hsum_cut : ∑ i ∈ A, (S_0 i ∩ R).card + ∑ i ∈ A, (forbid8 i ∩ R).card + ∑ i ∈ A, sl i ≤ A.card * r := by
      calc _ = ∑ i ∈ A, ((S_0 i ∩ R).card + (forbid8 i ∩ R).card + sl i) := by rw [← sum_add_distrib, ← sum_add_distrib]
        _ ≤ ∑ _i ∈ A, r := sum_le_sum hcut_i
        _ = A.card * r := by rw [sum_const, smul_eq_mul]
    dsimp only [sumR]; rw [sum_add_distrib, hsum_a, hsl_sum] at *
    omega
  have hExtFR_le6 : ExtF_R.card ≤ 6 := (card_le_card (filter_subset _ _)).trans hExt_le6
  have hExtFR_le_r : ExtF_R.card ≤ r + (if hf = true ∧ ¬ (r = 1 ∧ 3 ≤ A.card) then 1 else 0) := by
    have hle_sum : ∑ c ∈ R.filter (fun c => c.1 < 7), w c ≤
        4 * (R.filter fun c => c.1 < 7).card + (if hf = true ∧ ¬ (r = 1 ∧ 3 ≤ A.card) then 1 else 0) := by
      by_cases hhf : hf = true
      · by_cases h13 : r = 1 ∧ 3 ≤ A.card
        · rw [if_neg (fun h => h.2 h13), add_zero]
          obtain ⟨c_only, hR_eq⟩ := card_eq_one.mp h13.1
          have hc0_le4 : c_only = c0 → w c0 ≤ 4 := by
            intro hceq
            by_contra hgt; have hw5 : w c0 = 5 := by omega
            obtain ⟨hb2C, hc07⟩ := hhf_true hhf
            rw [hw_eq c0 hc07] at hw5
            have h2F : (Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c0).card = 2 := by
              dsimp only [Ext, L3, c8]; omega
            obtain ⟨D1, D2, hD12, hDeq⟩ := card_eq_two.mp h2F
            have hD1m := hDeq.symm ▸ mem_insert_self _ _
            have hD2m := hDeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
            have h1L3 := (mem_filter.mp hD1m).2.2.1; have h1c := (mem_filter.mp hD1m).2.2.2
            have h2L3 := (mem_filter.mp hD2m).2.2.1; have h2c := (mem_filter.mp hD2m).2.2.2
            have hdj12 : Disjoint D1 D2 := disjoint_left.mpr fun x h1 h2 =>
              hc3_prop ⟨D1, h1L3⟩ ⟨D2, h2L3⟩ (fun h => hD12 (Subtype.mk.inj h))
                ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩ (Fin.castSucc_injective 7 (h1c.trans h2c.symm))
            have hDQ : ∀ D ∈ ({D1, D2} : Finset Block13), 2 ≤ (D ∩ Q).card := fun D hD => by
              have hDm := hDeq ▸ hD; have hDE := (mem_filter.mp hDm).1
              have hDF1' := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2
              have hD3 := (mem_filter.mp (mem_sdiff.mp hDE).1).2
              have hdj : Disjoint (D ∩ Q) (D ∩ F) := disjoint_left.mpr fun x h1 h2 =>
                (mem_sdiff.mp (hQ_def ▸ (mem_inter.mp h1).2)).2 (mem_inter.mp h2).2
              have hun : (D ∩ Q) ∪ (D ∩ F) = D := by
                ext x; simp only [hQ_def, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
                by_cases hx : x ∈ F <;> simp [hx]
              have := card_union_of_disjoint hdj; rw [hun] at this; omega
            have hU4 : 4 ≤ ((D1 ∪ D2) ∩ Q).card := by
              rw [union_inter_distrib_right, card_union_of_disjoint (hdj12.mono inter_subset_left inter_subset_left)]
              have := hDQ D1 (mem_insert_self _ _); have := hDQ D2 (mem_insert_of_mem (mem_singleton_self _)); omega
            have hW4 : W.card = 4 := by rw [hWm, hm_def, if_pos hb2C]
            have hUW_ge2 : 2 ≤ ((D1 ∪ D2) ∩ W).card := by
              have hsd := card_sdiff_add_card_inter ((D1 ∪ D2) ∩ Q) (Q \ W)
              have hsub_W : ((D1 ∪ D2) ∩ Q) \ (Q \ W) ⊆ (D1 ∪ D2) ∩ W := fun x hx =>
                mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, by
                  by_contra h; exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, h⟩)⟩
              have hQW2 : (Q \ W).card = 2 := by rw [card_sdiff_of_subset hW_subQ, hQ6, hW4]
              have : (((D1 ∪ D2) ∩ Q) ∩ (Q \ W)).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hQW2)
              have := card_le_card hsub_W; omega
            have hdjA : Disjoint ((D1 ∪ D2) ∩ W) A_img := disjoint_left.mpr fun u hu1 hu2 => by
              obtain ⟨i, hiA, rfl⟩ := mem_image.mp hu2
              obtain ⟨c', hc'⟩ := (mem_filter.mp hiA).2
              have hc'eq : c' = c0 := hceq ▸ mem_singleton.mp (hR_eq ▸ (mem_inter.mp hc').2)
              have hc0f : c0 ∈ forbid8 i := by
                rcases mem_union.mp (mem_inter.mp hu1).1 with h1 | h2
                · exact h1c ▸ hforbid8_D i D1 h1L3 h1 h1L3
                · exact h2c ▸ hforbid8_D i D2 h2L3 h2 h2L3
              exact disjoint_left.mp (hS0_disj i) (hc'eq ▸ (mem_inter.mp hc').1) (mem_union_left _ hc0f)
            have hun_W : (((D1 ∪ D2) ∩ W) ∪ A_img).card ≤ W.card :=
              card_le_card (union_subset inter_subset_right hAimg_subW)
            rw [card_union_of_disjoint hdjA, hAimg_card, hW4] at hun_W; omega
          calc ∑ c ∈ R.filter (fun c => c.1 < 7), w c
              ≤ ∑ _c ∈ R.filter (fun c => c.1 < 7), 4 := sum_le_sum fun c hc => by
                have hceq : c = c_only := mem_singleton.mp (hR_eq ▸ (mem_filter.mp hc).1)
                by_cases h0 : c = c0; exact h0 ▸ hc0_le4 (hceq.symm.trans h0); exact hw_le4 c h0
            _ = 4 * (R.filter fun c => c.1 < 7).card := by rw [sum_const, smul_eq_mul, mul_comm]
        · rw [if_pos ⟨hhf, h13⟩]
          by_cases hc0m : c0 ∈ R.filter (fun c => c.1 < 7)
          · rw [← add_sum_erase _ _ hc0m]
            have hrest : ∑ c ∈ (R.filter fun c => c.1 < 7).erase c0, w c ≤
                4 * ((R.filter fun c => c.1 < 7).card - 1) := by
              calc _ ≤ ∑ _c ∈ (R.filter fun c => c.1 < 7).erase c0, 4 :=
                    sum_le_sum fun c hc => hw_le4 c (mem_erase.mp hc).1
                _ = 4 * ((R.filter fun c => c.1 < 7).erase c0).card := by rw [sum_const, smul_eq_mul, mul_comm]
                _ = _ := by rw [card_erase_of_mem hc0m]
            have hpos : 1 ≤ (R.filter fun c => c.1 < 7).card := card_pos.mpr ⟨c0, hc0m⟩
            omega
          · calc ∑ c ∈ R.filter (fun c => c.1 < 7), w c
                ≤ ∑ _c ∈ R.filter (fun c => c.1 < 7), 4 :=
                  sum_le_sum fun c hc => hw_le4 c (fun h => hc0m (h ▸ hc))
              _ = 4 * (R.filter fun c => c.1 < 7).card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := by omega
      · rw [if_neg (fun h => hhf h.1), add_zero]
        calc ∑ c ∈ R.filter (fun c => c.1 < 7), w c
            ≤ ∑ _c ∈ R.filter (fun c => c.1 < 7), 4 := sum_le_sum fun c _ => by
              by_cases h0 : c = c0; rw [h0]; rw [if_neg hhf] at hw_c0_if; exact hw_c0_if; exact hw_le4 c h0
          _ = 4 * (R.filter fun c => c.1 < 7).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsub_R : ∑ c ∈ R, w c = ∑ c ∈ R.filter (fun c => c.1 < 7), w c := by
      rw [← sum_subset (filter_subset _ _) (fun c hc hnc => by
        have heq : c = c7 := Fin.ext (by dsimp only [c7]; have := c.2; have : ¬ c.1 < 7 := fun h => hnc (mem_filter.mpr ⟨hc, h⟩); omega)
        rw [heq]; exact hw7)]
    have hr7_le : (R.filter fun c => c.1 < 7).card ≤ r := card_le_card (filter_subset _ _)
    omega
  have hExtFR_le_sumd : ExtF_R.card ≤
      A1.card + 2 * A2.card +
      5 * ((m - A.card) - (if b₂ ∈ C ∧ 1 ≤ A0.card ∧ i_s ∉ A then 1 else 0)) +
      (if b₂ ∈ C then 1 else 0) := by
    have hW_split : ExtF_R.card ≤ (Ext.filter fun D => ¬ D ⊆ Q ∧ Disjoint D W).card + ∑ i : Fin m, dF i := by
      let E_hit := ExtF_R.filter fun D => ¬ Disjoint D W
      have hsub : ExtF_R ⊆ (Ext.filter fun D => ¬ D ⊆ Q ∧ Disjoint D W) ∪ E_hit := fun D hD => by
        by_cases hdj : Disjoint D W
        · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hD).1, (mem_filter.mp hD).2.1, hdj⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hD, hdj⟩)
      refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
      have hhit_sub : E_hit ⊆ Finset.univ.biUnion fun i : Fin m => Ext.filter fun D => (eW i).1 ∈ D ∧ ¬ D ⊆ Q := fun D hD => by
        have hDR := (mem_filter.mp hD).1
        have hndj := (mem_filter.mp hD).2
        rw [Finset.not_disjoint_iff] at hndj
        obtain ⟨u, huD, huW⟩ := hndj
        exact mem_biUnion.mpr ⟨eW.symm ⟨u, huW⟩, mem_univ _,
          mem_filter.mpr ⟨(mem_filter.mp hDR).1, by simpa using huD, (mem_filter.mp hDR).2.1⟩⟩
      have hle_bi := (card_le_card hhit_sub).trans card_biUnion_le
      refine hle_bi.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
      rw [hdF_def i, hdExtF_def (eW i).1]
    have hav_W : (Ext.filter fun D => ¬ D ⊆ Q ∧ Disjoint D W).card ≤ if b₂ ∈ C then 1 else 0 := by
      have h1 := k8_extF_avoid_card_le L hlin hL3_le13 C hCL hC7
        (fun D hDL3 hDnC => hF_def ▸ hDF1 D hDL3 hDnC) W W (by rw [← hF_def, ← hQ_def]; exact hW_subQ) Subset.rfl
      dsimp only at h1; rw [← hF_def, ← hQ_def] at h1
      have hQW : (Q \ W).card = if b₂ ∈ C then 2 else 1 := by
        rw [card_sdiff_of_subset hW_subQ, hQ6, hWm, hm_def]; split_ifs <;> omega
      rw [hQW] at h1
      have h1' : (Ext.filter fun D => ¬ D ⊆ Q ∧ Disjoint D W).card ≤
          min 6 ((if b₂ ∈ C then 2 else 1) * ((if b₂ ∈ C then 2 else 1) - 1) / 2) :=
        (le_of_eq (congrArg Finset.card (by ext D; simp only [Ext, L3, mem_filter]))).trans h1
      by_cases hb2C : b₂ ∈ C
      · simp only [hb2C, ↓reduceIte] at h1' ⊢; exact h1'.trans (by decide)
      · simp only [hb2C, ↓reduceIte] at h1' ⊢; exact h1'.trans (by decide)
    have hsum_dF : ∑ i : Fin m, dF i ≤ A1.card + 2 * A2.card +
        5 * ((m - A.card) - (if b₂ ∈ C ∧ 1 ≤ A0.card ∧ i_s ∉ A then 1 else 0)) := by
      have hsplit : ∑ i : Fin m, dF i = ∑ i ∈ A, dF i + ∑ i ∈ Finset.univ \ A, dF i := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ A)]
      rw [hsplit]
      have hA_d : ∑ i ∈ A, dF i = A1.card + 2 * A2.card := by
        rw [← hunA, sum_union hdj012, sum_union hdj01]
        have s0 : ∑ i ∈ A0, dF i = 0 := sum_eq_zero fun i hi => (mem_filter.mp hi).2
        have s1 : ∑ i ∈ A1, dF i = A1.card := by
          calc _ = ∑ _i ∈ A1, 1 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
            _ = A1.card := by simp
        have s2 : ∑ i ∈ A2, dF i = 2 * A2.card := by
          calc _ = ∑ _i ∈ A2, 2 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
            _ = 2 * A2.card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hout_card : (Finset.univ \ A).card = m - A.card := by
        rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
      have hout_d : ∑ i ∈ Finset.univ \ A, dF i ≤
          5 * ((m - A.card) - (if b₂ ∈ C ∧ 1 ≤ A0.card ∧ i_s ∉ A then 1 else 0)) := by
        split_ifs with h
        · obtain ⟨hb2C, hA0pos, his_nA⟩ := h
          obtain ⟨i0, hi0⟩ := card_pos.mp hA0pos
          have hd_s0 : dF i_s = 0 := by
            have hle := hs_min (eW i0).1 (by rw [if_pos hb2C]; exact (eW i0).2)
            have h0 := (mem_filter.mp hi0).2
            rw [hdF_def i_s, his_val]; rw [hdF_def i0] at h0; omega
          have his_mem : i_s ∈ Finset.univ \ A := mem_sdiff.mpr ⟨mem_univ _, his_nA⟩
          rw [← add_sum_erase _ _ his_mem, hd_s0, zero_add]
          calc ∑ i ∈ (Finset.univ \ A).erase i_s, dF i
              ≤ ∑ _i ∈ (Finset.univ \ A).erase i_s, 5 := sum_le_sum fun i _ => (hforbid8_bd i).2
            _ = 5 * ((Finset.univ \ A).erase i_s).card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ = 5 * (m - A.card - 1) := by rw [card_erase_of_mem his_mem, hout_card]
        · calc ∑ i ∈ Finset.univ \ A, dF i
              ≤ ∑ _i ∈ Finset.univ \ A, 5 := sum_le_sum fun i _ => (hforbid8_bd i).2
            _ = 5 * (Finset.univ \ A).card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ = 5 * (m - A.card - 0) := by rw [hout_card, Nat.sub_zero]
      omega
    omega
  have hsched_class : ∑ i ∈ A, (S_0 i ∩ R).card ≤
      (A0.card - (if in_s = 1 ∧ sc = 0 then 1 else 0)) * min 3 r +
      (if in_s = 1 ∧ sc = 0 then min 2 (r - 1) else 0) +
      (A1.card - (if in_s = 1 ∧ sc = 1 then 1 else 0)) * min 2 (r - 1) +
      (if in_s = 1 ∧ sc = 1 then min 1 (r - 2) else 0) + A2.card := by
    have hpt_le : ∀ i ∈ A, (S_0 i ∩ R).card ≤ min (need i) (r - sl i) := fun i hi => by
      have h1 : (S_0 i ∩ R).card ≤ need i := (card_le_card inter_subset_left).trans (le_of_eq (hS0_card i))
      have h2 := hcut_i i hi
      exact le_min h1 (by omega)
    rw [← hunA, sum_union hdj012, sum_union hdj01]
    have hS2 : ∑ i ∈ A2, (S_0 i ∩ R).card ≤ A2.card := by
      calc _ ≤ ∑ _i ∈ A2, 1 := sum_le_sum fun i hi => by
            have hiA := (mem_filter.mp hi).1; have hd2 := (mem_filter.mp hi).2
            have hnis : i ≠ i_s := fun h => by have := (hA_dF i hiA).2 h; omega
            have h1 := (hpt_le i hiA).trans (min_le_left _ _)
            rw [hneed_def i, if_neg hnis, hd2] at h1; omega
        _ = A2.card := by simp
    have hS0 : ∑ i ∈ A0, (S_0 i ∩ R).card ≤
        (A0.card - (if in_s = 1 ∧ sc = 0 then 1 else 0)) * min 3 r +
        (if in_s = 1 ∧ sc = 0 then min 2 (r - 1) else 0) := by
      by_cases h0s : in_s = 1 ∧ sc = 0
      · rw [if_pos h0s, if_pos h0s]
        have hisA : i_s ∈ A := by by_cases h : i_s ∈ A; exact h; simp [in_s, h] at h0s
        have hds0 : dF i_s = 0 := by
          have hle := (hA_dF i_s hisA).2 rfl
          dsimp only [sc] at h0s; by_contra hne
          have h1 : dF i_s = 1 := by omega
          rw [if_pos ⟨hisA, h1⟩] at h0s; omega
        have his0 : i_s ∈ A0 := mem_filter.mpr ⟨hisA, hds0⟩
        rw [← add_sum_erase _ _ his0, add_comm]
        refine Nat.add_le_add ?_ ?_
        · calc ∑ i ∈ A0.erase i_s, (S_0 i ∩ R).card
              ≤ ∑ _i ∈ A0.erase i_s, min 3 r := sum_le_sum fun i hi => by
                have hiA := (mem_filter.mp (mem_of_mem_erase hi)).1
                have hd0 := (mem_filter.mp (mem_of_mem_erase hi)).2
                have h1 := hpt_le i hiA
                rw [hneed_def i] at h1; dsimp only [sl] at h1; rw [if_neg (mem_erase.mp hi).1, hd0] at h1; omega
            _ = (A0.card - 1) * min 3 r := by rw [sum_const, smul_eq_mul, card_erase_of_mem his0]
        · have h1 := hpt_le i_s hisA
          rw [hneed_def i_s] at h1; dsimp only [sl] at h1
          simp only [↓reduceIte, hds0] at h1; omega
      · rw [if_neg h0s, if_neg h0s, Nat.sub_zero, add_zero]
        calc ∑ i ∈ A0, (S_0 i ∩ R).card
            ≤ ∑ _i ∈ A0, min 3 r := sum_le_sum fun i hi => by
              have hiA := (mem_filter.mp hi).1; have hd0 := (mem_filter.mp hi).2
              have h1 := hpt_le i hiA
              rw [hneed_def i] at h1; dsimp only [sl] at h1; split_ifs at h1 <;> omega
          _ = A0.card * min 3 r := by rw [sum_const, smul_eq_mul]
    have hS1 : ∑ i ∈ A1, (S_0 i ∩ R).card ≤
        (A1.card - (if in_s = 1 ∧ sc = 1 then 1 else 0)) * min 2 (r - 1) +
        (if in_s = 1 ∧ sc = 1 then min 1 (r - 2) else 0) := by
      by_cases h1s : in_s = 1 ∧ sc = 1
      · rw [if_pos h1s, if_pos h1s]
        have hisA : i_s ∈ A := by by_cases h : i_s ∈ A; exact h; simp [in_s, h] at h1s
        have hds1 : dF i_s = 1 := by by_cases h : dF i_s = 1; exact h; simp [sc, h] at h1s
        have his1 : i_s ∈ A1 := mem_filter.mpr ⟨hisA, hds1⟩
        rw [← add_sum_erase _ _ his1, add_comm]
        refine Nat.add_le_add ?_ ?_
        · calc ∑ i ∈ A1.erase i_s, (S_0 i ∩ R).card
              ≤ ∑ _i ∈ A1.erase i_s, min 2 (r - 1) := sum_le_sum fun i hi => by
                have hiA := (mem_filter.mp (mem_of_mem_erase hi)).1
                have hd1 := (mem_filter.mp (mem_of_mem_erase hi)).2
                have h1 := hpt_le i hiA
                rw [hneed_def i] at h1; dsimp only [sl] at h1
                rw [if_neg (mem_erase.mp hi).1, hd1, if_pos rfl] at h1; omega
            _ = (A1.card - 1) * min 2 (r - 1) := by rw [sum_const, smul_eq_mul, card_erase_of_mem his1]
        · have h1 := hpt_le i_s hisA
          rw [hneed_def i_s] at h1; dsimp only [sl] at h1
          simp only [↓reduceIte, hds1] at h1; omega
      · rw [if_neg h1s, if_neg h1s, Nat.sub_zero, add_zero]
        calc ∑ i ∈ A1, (S_0 i ∩ R).card
            ≤ ∑ _i ∈ A1, min 2 (r - 1) := sum_le_sum fun i hi => by
              have hiA := (mem_filter.mp hi).1; have hd1 := (mem_filter.mp hi).2
              have h1 := hpt_le i hiA
              rw [hneed_def i] at h1; dsimp only [sl] at h1; split_ifs at h1 <;> omega
          _ = A1.card * min 2 (r - 1) := by rw [sum_const, smul_eq_mul]
    omega
  have hsched_sl : ∑ i ∈ A, (S_0 i ∩ R).card ≤ A.card * r - (A1.card + in_s + ∑ i ∈ A, d4v i) := by
    have h1 : ∑ i ∈ A, (S_0 i ∩ R).card + ∑ i ∈ A, sl i ≤ A.card * r := by
      calc _ = ∑ i ∈ A, ((S_0 i ∩ R).card + sl i) := by rw [← sum_add_distrib]
        _ ≤ ∑ _i ∈ A, r := sum_le_sum fun i hi => by have := hcut_i i hi; omega
        _ = A.card * r := by rw [sum_const, smul_eq_mul]
    omega
  have hF2 : sumR ≤ 3 * r +
      min 6 (min (r + (if hf = true ∧ ¬ (r = 1 ∧ 3 ≤ A.card) then 1 else 0))
        (A1.card + 2 * A2.card +
          5 * ((m - A.card) - (if b₂ ∈ C ∧ 1 ≤ A0.card ∧ i_s ∉ A then 1 else 0)) +
          (if b₂ ∈ C then 1 else 0))) +
      min ((A0.card - (if in_s = 1 ∧ sc = 0 then 1 else 0)) * min 3 r +
           (if in_s = 1 ∧ sc = 0 then min 2 (r - 1) else 0) +
           (A1.card - (if in_s = 1 ∧ sc = 1 then 1 else 0)) * min 2 (r - 1) +
           (if in_s = 1 ∧ sc = 1 then min 1 (r - 2) else 0) + A2.card)
          (A.card * r - (A1.card + in_s + ∑ i ∈ A, d4v i)) := by
    dsimp only [sumR]; rw [sum_add_distrib, hsum_a]
    have hE := le_min hExtFR_le6 (le_min hExtFR_le_r hExtFR_le_sumd)
    have hS := le_min hsched_class hsched_sl
    omega
  have hA_le_m : A.card ≤ m := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_fin])
  have hins_le : in_s ≤ 1 := by dsimp only [in_s]; split_ifs <;> omega
  have hsc_le : sc ≤ 1 := by dsimp only [sc]; split_ifs <;> omega
  have hins0 : in_s = 0 → A.card < m := fun h => by
    have his_nA : i_s ∉ A := by intro hm; simp [in_s, hm] at h
    have hsub : A ⊆ Finset.univ.erase i_s := fun i hi => mem_erase.mpr ⟨fun heq => his_nA (heq ▸ hi), mem_univ i⟩
    have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    have hmpos : 1 ≤ m := by rw [hm_def]; split_ifs <;> omega
    omega
  have hsc0 : in_s = 1 → sc = 0 → 1 ≤ A0.card := fun h1 h0 => by
    have hisA : i_s ∈ A := by by_cases hm : i_s ∈ A; exact hm; simp [in_s, hm] at h1
    have hds0 : dF i_s = 0 := by
      have hle := (hA_dF i_s hisA).2 rfl
      dsimp only [sc] at h0; by_contra hne
      have : dF i_s = 1 := by omega
      rw [if_pos ⟨hisA, this⟩] at h0; omega
    exact card_pos.mpr ⟨i_s, mem_filter.mpr ⟨hisA, hds0⟩⟩
  have hsc1 : in_s = 1 → sc = 1 → 1 ≤ A1.card := fun h1 h0 => by
    have hisA : i_s ∈ A := by by_cases hm : i_s ∈ A; exact hm; simp [in_s, hm] at h1
    have hds1 : dF i_s = 1 := by by_cases hm : dF i_s = 1; exact hm; simp [sc, hm] at h0
    exact card_pos.mpr ⟨i_s, mem_filter.mpr ⟨hisA, hds1⟩⟩
  have hQA_card : (Q \ A_img).card = 6 - A.card := by
    rw [card_sdiff_of_subset (hAimg_subW.trans hW_subQ), hQ6, hAimg_card]
  have heFav_raw := k8_extF_avoid_card_le L hlin hL3_le13 C hCL hC7
    (fun D hDL3 hDnC => hF_def ▸ hDF1 D hDL3 hDnC) W A_img (by rw [← hF_def, ← hQ_def]; exact hW_subQ) hAimg_subW
  dsimp only at heFav_raw; rw [← hF_def, ← hQ_def, hQA_card] at heFav_raw
  have heFav_bd : ExtF_av.card ≤ min 6 ((6 - A.card) * (6 - A.card - 1) / 2) :=
    (le_of_eq (congrArg Finset.card (by ext D; simp only [ExtF_av, Ext, L3, mem_filter]))).trans heFav_raw
  have hApos : 1 ≤ A.card := card_pos.mpr hAne
  by_cases hb2C : b₂ ∈ C
  · have hm4 : m = 4 := hm_def.trans (if_pos hb2C)
    have hd4_0 : ∑ i ∈ A, d4v i = 0 := sum_eq_zero fun i _ => if_neg (fun h => h.1 hb2C)
    have hsmin2 : in_s = 1 → sc = 1 → A0.card = 0 := fun h1 h0 => by
      have hisA : i_s ∈ A := by by_cases hm : i_s ∈ A; exact hm; simp [in_s, hm] at h1
      have hds1 : dF i_s = 1 := by by_cases hm : dF i_s = 1; exact hm; simp [sc, hm] at h0
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro i hi; have hi0 := (mem_filter.mp hi).2
      have hle := hs_min (eW i).1 (by rw [if_pos hb2C]; exact (eW i).2)
      rw [hdF_def i_s, his_val] at hds1; rw [hdF_def i] at hi0; omega
    have heFav : ExtF_av.card ≤ if A0.card + A1.card + A2.card = 4 then 1
        else if A0.card + A1.card + A2.card = 3 then 3 else 6 := by
      rw [hA_part]; rcases (by omega : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4) with h | h | h | h <;>
        (rw [h] at heFav_bd ⊢; norm_num at heFav_bd ⊢; exact heFav_bd)
    have hF1' : sumR ≤ 3 * r + ExtF_av.card + (A0.card + A1.card + A2.card) * r - (A1.card + in_s) := by
      rw [hA_part]; rw [hd4_0, add_zero] at hF1; exact hF1
    have hF2' : sumR ≤ 3 * r +
        min 6 (min (r + (if hf = true ∧ ¬ (r = 1 ∧ 3 ≤ A0.card + A1.card + A2.card) then 1 else 0))
          (A1.card + 2 * A2.card +
            5 * ((4 - (A0.card + A1.card + A2.card)) - (if 1 ≤ A0.card ∧ in_s = 0 then 1 else 0)) + 1)) +
        min ((A0.card - (if in_s = 1 ∧ sc = 0 then 1 else 0)) * min 3 r +
             (if in_s = 1 ∧ sc = 0 then min 2 (r - 1) else 0) +
             (A1.card - (if in_s = 1 ∧ sc = 1 then 1 else 0)) * min 2 (r - 1) +
             (if in_s = 1 ∧ sc = 1 then min 1 (r - 2) else 0) + A2.card)
            ((A0.card + A1.card + A2.card) * r - (A1.card + in_s)) := by
      have hiff : (b₂ ∈ C ∧ 1 ≤ A0.card ∧ i_s ∉ A) ↔ (1 ≤ A0.card ∧ in_s = 0) := by
        dsimp only [in_s]; by_cases hisA : i_s ∈ A <;> simp [hb2C, hisA]
      have hite : (if b₂ ∈ C ∧ 1 ≤ A0.card ∧ i_s ∉ A then 1 else 0) = if 1 ≤ A0.card ∧ in_s = 0 then 1 else 0 :=
        if_congr hiff rfl rfl
      have hmsub : m - A.card = 4 - (A0.card + A1.card + A2.card) := by omega
      rw [if_pos hb2C, hd4_0, add_zero, hite, hmsub, ← hA_part] at hF2
      exact hF2
    have hres := k8_hcut_arith_k4_2 hf A0.card A1.card A2.card in_s sc ExtF_av.card r sumR
      hR1 hR7 (by rw [hA_part]; exact card_pos.mpr hAne) (by rw [hA_part]; omega)
      hins_le (fun h => by rw [hA_part]; have := hins0 h; omega)
      hsc_le hsc0 hsc1 hsmin2
      (fun h => by have := hr1_sl h; omega) hr2_s1 heFav hF1' hF2'
    refine ⟨hres.1, hres.2.1, fun ha0 hge => ?_, hres.2.2.2.1, hres.2.2.2.2⟩
    obtain ⟨hr1', ha1', hins'⟩ := hres.2.2.1 ha0 hge
    exact ⟨hb2C, hr1', ha1', fun hisA => by dsimp only [in_s] at hins'; rw [if_pos hisA] at hins'; omega⟩
  · have hm5 : m = 5 := hm_def.trans (if_neg hb2C)
    have hhf_f : hf = false := hhf_k1 hb2C
    have hd4_ge : (if 2 + (1 - in_s) ≤ 5 - (A0.card + A1.card + A2.card) then 0
        else 2 + (1 - in_s) - (5 - (A0.card + A1.card + A2.card))) ≤ ∑ i ∈ A, d4v i := by
      rw [hA_part]
      have hsum_d4 : ∑ i ∈ A, d4v i = (b₂ ∩ A_img).card := by
        have heq : ∑ i ∈ A, d4v i = (A.filter fun i => (eW i).1 ∈ b₂).card := by
          rw [card_filter]; refine sum_congr rfl fun i _ => by simp [d4v, hb2C]
        rw [heq]
        have himg : (A.filter fun i => (eW i).1 ∈ b₂).image (fun i => (eW i).1) = b₂ ∩ A_img := by
          ext u; simp only [A_img, mem_image, mem_filter, mem_inter]
          constructor
          · rintro ⟨i, ⟨hiA, hub2⟩, rfl⟩; exact ⟨hub2, i, hiA, rfl⟩
          · rintro ⟨hub2, i, hiA, rfl⟩; exact ⟨i, ⟨hiA, hub2⟩, rfl⟩
        rw [← himg, card_image_of_injOn fun a _ b _ h => eW.injective (Subtype.ext h)]
      rw [hsum_d4]
      have hb2W2 := (hb2W_ge2 hb2C).1
      have hsnb2 := hs_nb2 hb2C
      have hsub_u : b₂ ∩ W ⊆ (b₂ ∩ A_img) ∪ ((W \ A_img) \ (if i_s ∈ A then ∅ else {s})) := fun u hu => by
        by_cases huA : u ∈ A_img
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hu).1, huA⟩)
        · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hu).2, huA⟩, ?_⟩)
          split_ifs
          · exact notMem_empty u
          · exact fun h => hsnb2 ((mem_singleton.mp h) ▸ (mem_inter.mp hu).1)
      have hle := (card_le_card hsub_u).trans (card_union_le _ _)
      have hW5 : W.card = 5 := by rw [hWm, hm5]
      have hWA : (W \ A_img).card = 5 - A.card := by rw [card_sdiff_of_subset hAimg_subW, hW5, hAimg_card]
      have hrem : ((W \ A_img) \ (if i_s ∈ A then ∅ else {s})).card = 5 - A.card - (1 - in_s) := by
        dsimp only [in_s]
        by_cases hisA : i_s ∈ A
        · rw [if_pos hisA, if_pos hisA, sdiff_empty, hWA]; omega
        · rw [if_neg hisA, if_neg hisA]
          have hsmem : s ∈ W \ A_img := mem_sdiff.mpr ⟨hsW, fun h => by
            obtain ⟨i, hiA, hi_eq⟩ := mem_image.mp h
            exact hisA ((eW.injective (Subtype.ext (hi_eq.trans his_val.symm))) ▸ hiA)⟩
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr hsmem), card_singleton, hWA]
      rw [hrem] at hle; split_ifs <;> omega
    have heFav : ExtF_av.card ≤ if A0.card + A1.card + A2.card = 5 then 0
        else if A0.card + A1.card + A2.card = 4 then 1
        else if A0.card + A1.card + A2.card = 3 then 3 else 6 := by
      rw [hA_part]; rcases (by omega : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5) with h | h | h | h | h <;>
        (rw [h] at heFav_bd ⊢; norm_num at heFav_bd ⊢; exact heFav_bd)
    have hF1' : sumR ≤ 3 * r + ExtF_av.card + (A0.card + A1.card + A2.card) * r - (A1.card + in_s + ∑ i ∈ A, d4v i) := by
      rw [hA_part]; exact hF1
    have hF2' : sumR ≤ 3 * r +
        min 6 (min r (A1.card + 2 * A2.card + 5 * (5 - (A0.card + A1.card + A2.card)))) +
        min ((A0.card - (if in_s = 1 ∧ sc = 0 then 1 else 0)) * min 3 r +
             (if in_s = 1 ∧ sc = 0 then min 2 (r - 1) else 0) +
             (A1.card - (if in_s = 1 ∧ sc = 1 then 1 else 0)) * min 2 (r - 1) +
             (if in_s = 1 ∧ sc = 1 then min 1 (r - 2) else 0) + A2.card)
            ((A0.card + A1.card + A2.card) * r - (A1.card + in_s + ∑ i ∈ A, d4v i)) := by
      have hmsub : m - A.card = 5 - (A0.card + A1.card + A2.card) := by omega
      have h1 : (if hf = true ∧ ¬ (r = 1 ∧ 3 ≤ A.card) then 1 else 0) = 0 := if_neg (by simp [hhf_f])
      have h2 : (if b₂ ∈ C ∧ 1 ≤ A0.card ∧ i_s ∉ A then 1 else 0) = 0 := if_neg (by simp [hb2C])
      have h3 : (if b₂ ∈ C then 1 else 0) = 0 := if_neg hb2C
      rw [h1, h2, h3, hmsub, add_zero, Nat.sub_zero, add_zero, ← hA_part] at hF2; exact hF2
    have hres := k8_hcut_arith_k4_1 A0.card A1.card A2.card in_s sc (∑ i ∈ A, d4v i) ExtF_av.card r sumR
      hR1 hR7 (by rw [hA_part]; exact card_pos.mpr hAne) (by rw [hA_part]; omega)
      hins_le (fun h => by rw [hA_part]; have := hins0 h; omega)
      hsc_le hsc0 hsc1 hd4_ge hr1_sl hr2_s1 heFav hF1' hF2'
    exact ⟨hres.1, hres.2.1, fun ha0 hge => False.elim (hres.2.2.1 ha0 hge), hres.2.2.2.1, hres.2.2.2.2⟩

set_option maxHeartbeats 6400000 in
/-- Master `k = 8` Stage 2 `MQF` builder for BOTH `k_4 = 1` (`b₂ ∉ C`) and `k_4 = 2` (`b₂ ∈ C`),
covering both Hall-pass and Hall-fail colorings of `L_3`! -/
lemma k8_build_MQF (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card) (hC7 : C.card = 7)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (hb1C : b₁ ∈ C)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hstruct :
      (∀ c : Fin 7, (((L.filter fun b => 3 ≤ b.card) \ C).filter fun D =>
          ∃ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 = D ∧ c3 A = c).card ≤ 1) ∨
      (b₂ ∈ C ∧ ∃ c0 : Fin 7,
        (((L.filter fun b => 3 ≤ b.card) \ C).filter fun D =>
          ∃ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 = D ∧ c3 A = c0).card = 2 ∧
        ∀ c : Fin 7, c ≠ c0 → (((L.filter fun b => 3 ≤ b.card) \ C).filter fun D =>
          ∃ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 = D ∧ c3 A = c).card ≤ 1))
    (col : Block13 → Fin 8)
    (_hcol_disj : ∀ e ∈ L.filter fun e => e.card = 2 ∧
        e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
      Disjoint e (((L.filter fun b => 3 ≤ b.card).filter fun b =>
        ∃ hb : b ∈ L.filter fun b => 3 ≤ b.card, Fin.castSucc (c3 ⟨b, hb⟩) = col e).biUnion id))
    (_hcol_prop : ∀ e₁ ∈ L.filter fun e => e.card = 2 ∧
        e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
      ∀ e₂ ∈ L.filter fun e => e.card = 2 ∧
        e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
      e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    let Q := Finset.univ \ F
    let L3 := L.filter fun b => 3 ≤ b.card
    let Ext := L3 \ C
    let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
    let EQF := L.filter fun e => e.card = 2 ∧ ¬ e ⊆ Q ∧ ¬ e ⊆ F
    let c8 : ↑L3 → Fin 8 := fun A => Fin.castSucc (c3 A)
    let S (c : Fin 8) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c8 ⟨b, hb⟩ = c).biUnion id
    let W : Block13 := if b₂ ∈ C then Q \ (b₁ ∪ b₂) else Q \ b₁
    let dExtF (u : Fin 13) : ℕ := (Ext.filter fun b => u ∈ b ∧ ¬ b ⊆ Q).card
    ∃ (s : Fin 13) (MQF : Fin 8 → Finset Block13),
      s ∈ W ∧
      (∀ c, MQF c ⊆ EQF) ∧
      (∀ c, ∀ e₁ ∈ MQF c, ∀ e₂ ∈ MQF c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ MQF c, Disjoint e (S c)) ∧
      (∀ c, ∀ e ∈ MQF c, ∀ e' ∈ EQQ, col e' = c → Disjoint e e') ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (MQF c₁) (MQF c₂)) ∧
      (∀ u ∈ W, ((EQF.filter fun e => u ∈ e) ∩ Finset.univ.biUnion MQF).card =
        if u = s then 2 - dExtF u else 3 - dExtF u) := by
  intro F Q L3 Ext EQQ EQF c8 S W dExtF
  have hFdjQ : Disjoint F Q := disjoint_sdiff_self_right
  have hQ6 : Q.card = 6 := by rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  have hCL_L : C ⊆ L := hCL.trans (filter_subset _ _)
  have hExt_le6 : Ext.card ≤ 6 := by rw [card_sdiff_of_subset hCL, hC7]; omega
  -- Helper: any two blocks in C intersect (Fano), so c3 is bijective on C!
  have hC_int : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty := fun A hA B hB hne => by
    by_contra hno; rw [not_nonempty_iff_eq_empty] at hno
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hBF3 A hA]; omega : 0 < (A ∩ F).card)
    have hxA := (mem_inter.mp hx).1; have hxF := (mem_inter.mp hx).2
    have hxnB : x ∉ B := fun h => notMem_empty x (hno ▸ mem_inter.mpr ⟨hxA, h⟩)
    let Cx := (C.filter fun D => x ∈ D).erase A
    have hCx2 : Cx.card = 2 := by rw [card_erase_of_mem (mem_filter.mpr ⟨hA, hxA⟩), (mem_filter.mp hxF).2]
    have hcovB : B ∩ F ⊆ Cx.biUnion fun D => D ∩ B := fun y hy => by
      have hyB := (mem_inter.mp hy).1; have hyF := (mem_inter.mp hy).2
      obtain ⟨D, hDC, hxD, hyD⟩ := (fano_pair_covered_by_C L hlin C hCL hF7 hBF3).1 x hxF y hyF (fun h => hxnB (h ▸ hyB))
      have hDA : D ≠ A := fun h => notMem_empty y (hno ▸ mem_inter.mpr ⟨h ▸ hyD, hyB⟩)
      exact mem_biUnion.mpr ⟨D, mem_erase.mpr ⟨hDA, mem_filter.mpr ⟨hDC, hxD⟩⟩, mem_inter.mpr ⟨hyD, hyB⟩⟩
    have hle2 : (B ∩ F).card ≤ 2 := (card_le_card hcovB).trans (card_biUnion_le.trans (by
      calc ∑ D ∈ Cx, (D ∩ B).card ≤ ∑ _D ∈ Cx, 1 := sum_le_sum fun D hD => by
            have hDC := (mem_filter.mp (mem_of_mem_erase hD)).1
            have hDB : D ≠ B := fun h => hxnB (h ▸ (mem_filter.mp (mem_of_mem_erase hD)).2)
            exact hlin D (hCL_L hDC) B (hCL_L hB) hDB
        _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hCx2]))
    have h3 : (B ∩ F).card = 3 := hBF3 B hB; omega
  have hC_surj : ∀ c : Fin 7, ∃ (B : Block13) (hB : B ∈ C), c3 ⟨B, hCL hB⟩ = c := by
    let fC : ↑C → Fin 7 := fun B => c3 ⟨B.1, hCL B.2⟩
    have hinj : Function.Injective fC := fun A B heq => by
      by_contra hne; exact hc3_prop _ _ (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
        (hC_int A.1 A.2 B.1 B.2 (fun h => hne (Subtype.ext h))) heq
    have hbij : Function.Bijective fC := (Fintype.bijective_iff_injective_and_card fC).mpr
      ⟨hinj, by rw [Fintype.card_coe, hC7, Fintype.card_fin]⟩
    intro c; obtain ⟨B, hBc⟩ := hbij.2 c; exact ⟨B.1, B.2, hBc⟩
  -- Weight function w c = (S c ∩ F).card and exact ExtF counting!
  let w (c : Fin 8) : ℕ := (S c ∩ F).card
  let c7 : Fin 8 := ⟨7, by omega⟩
  have hS7_empty : S c7 = ∅ := by
    ext x; simp only [S, mem_biUnion, mem_filter, id_eq, notMem_empty, iff_false, not_exists, not_and]
    intro b h1 _
    obtain ⟨hb, hbc⟩ := h1.2
    exact absurd (congrArg Fin.val hbc) (by have := (c3 ⟨b, hb⟩).2; simp [c7, c8]; omega)
  have hw7 : w c7 = 0 := by simp [w, hS7_empty]
  have hw_eq : ∀ c : Fin 8, c.1 < 7 →
      w c = 3 + (Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c).card := fun c hc7 => by
    let c' : Fin 7 := ⟨c.1, hc7⟩
    have hc_eq : Fin.castSucc c' = c := Fin.ext rfl
    obtain ⟨B, hBC, hBc⟩ := hC_surj c'
    have hBL3 : B ∈ L3 := hCL hBC
    have hBcol : c8 ⟨B, hBL3⟩ = c := by dsimp only [c8]; rw [hBc, hc_eq]
    let Ec := L3.filter fun b => ∃ hb : b ∈ L3, c8 ⟨b, hb⟩ = c
    have hpw : (Ec : Set Block13).PairwiseDisjoint (fun b => b ∩ F) := fun a ha b hb hne => by
      obtain ⟨haL3, _, hac⟩ := mem_filter.mp ha
      obtain ⟨hbL3, _, hbc⟩ := mem_filter.mp hb
      refine disjoint_left.mpr fun x h1 h2 => ?_
      exact hc3_prop ⟨a, haL3⟩ ⟨b, hbL3⟩ (fun h => hne (Subtype.mk.inj h))
        ⟨x, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩
        (Fin.castSucc_injective 7 (hac.trans hbc.symm))
    have hScF : S c ∩ F = Ec.biUnion fun b => b ∩ F := by
      ext x; simp only [S, Ec, mem_inter, mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨b, hb, hxb⟩, hxF⟩ => ⟨b, hb, hxb, hxF⟩, fun ⟨b, hb, hxb, hxF⟩ => ⟨⟨b, hb, hxb⟩, hxF⟩⟩
    have hBM : B ∈ Ec := mem_filter.mpr ⟨hBL3, hBL3, hBcol⟩
    have hEc_er : Ec.erase B = Ext.filter fun D => ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c := by
      ext D; simp only [Ec, Ext, mem_erase, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hDB, hDL3, hDL3', hDc⟩
        refine ⟨⟨hDL3, fun hDC => ?_⟩, hDL3', hDc⟩
        exact hc3_prop ⟨D, hDL3⟩ ⟨B, hBL3⟩ (fun h => hDB (Subtype.mk.inj h))
          (hC_int D hDC B hBC hDB) (Fin.castSucc_injective 7 (hDc.trans hBcol.symm))
      · rintro ⟨⟨hDL3, hDnC⟩, hDL3', hDc⟩
        exact ⟨fun h => hDnC (h ▸ hBC), hDL3, hDL3', hDc⟩
    have hsum : w c = 3 + ∑ D ∈ Ec.erase B, (D ∩ F).card := by
      dsimp only [w]
      rw [hScF, card_biUnion hpw, ← add_sum_erase _ _ hBM, hBF3 B hBC]
    rw [hsum, hEc_er]
    congr 1
    have hpt : ∀ D ∈ Ext.filter (fun D => ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c),
        (D ∩ F).card = if ¬ D ⊆ Q then 1 else 0 := fun D hD => by
      have hDE := (mem_filter.mp hD).1
      have hDF1' : (D ∩ F).card ≤ 1 := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2
      by_cases hsubQ : D ⊆ Q
      · rw [if_neg (not_not.mpr hsubQ), card_eq_zero, eq_empty_iff_forall_notMem]
        intro x hx; exact (mem_sdiff.mp (hsubQ (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
      · rw [if_pos hsubQ]
        have hpos : 0 < (D ∩ F).card := by
          by_contra h0; rw [Nat.not_lt, Nat.le_zero, card_eq_zero] at h0
          apply hsubQ; intro x hxD; refine mem_sdiff.mpr ⟨mem_univ x, fun hxF => ?_⟩
          exact notMem_empty x (h0 ▸ mem_inter.mpr ⟨hxD, hxF⟩)
        omega
    rw [sum_congr rfl hpt, ← card_filter]
    congr 1; ext D; simp only [mem_filter]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hw_ge3 : ∀ c : Fin 8, c.1 < 7 → 3 ≤ w c := fun c hc7 => by rw [hw_eq c hc7]; omega
  -- Extract (hf : Bool, c0 : Fin 8) from hstruct!
  have hstruct_c0 : ∃ (hf : Bool) (c0 : Fin 8),
      (b₂ ∉ C → hf = false) ∧
      (∀ c : Fin 8, c ≠ c0 → w c ≤ 4) ∧
      (w c0 ≤ if hf = true then 5 else 4) ∧
      (hf = true → b₂ ∈ C ∧ c0.1 < 7 ∧
        (Ext.filter fun D => ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c0).card = 2) := by
    rcases hstruct with hpass | ⟨hb2C, c0_7, hc0_2, hoth⟩
    · refine ⟨false, ⟨0, by omega⟩, fun _ => rfl, fun c _ => ?_, ?_, fun h => by simp at h⟩
      · by_cases h7 : c.1 < 7
        · rw [hw_eq c h7]
          have hsub : (Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c) ⊆
              Ext.filter fun D => ∃ A : ↑L3, A.1 = D ∧ c3 A = ⟨c.1, h7⟩ := fun D hD => by
            obtain ⟨hDE, _, hDL3, hDc⟩ := mem_filter.mp hD
            exact mem_filter.mpr ⟨hDE, ⟨D, hDL3⟩, rfl, Fin.ext (by simpa [c8] using congrArg Fin.val hDc)⟩
          have h1 := (card_le_card hsub).trans (hpass ⟨c.1, h7⟩); omega
        · have heq : c = c7 := Fin.ext (by dsimp only [c7]; have := c.2; omega)
          rw [heq, hw7]; omega
      · rw [if_neg (by decide), hw_eq ⟨0, by decide⟩ (by decide)]
        have hsub : (Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = ⟨0, by decide⟩) ⊆
            Ext.filter fun D => ∃ A : ↑L3, A.1 = D ∧ c3 A = ⟨0, by decide⟩ := fun D hD => by
          obtain ⟨hDE, _, hDL3, hDc⟩ := mem_filter.mp hD
          exact mem_filter.mpr ⟨hDE, ⟨D, hDL3⟩, rfl, Fin.ext (by simpa [c8] using congrArg Fin.val hDc)⟩
        have h1 := (card_le_card hsub).trans (hpass ⟨0, by decide⟩); omega
    · refine ⟨true, Fin.castSucc c0_7, fun h => absurd hb2C h, fun c hne => ?_, ?_, ?_⟩
      · by_cases h7 : c.1 < 7
        · rw [hw_eq c h7]
          have hne7 : (⟨c.1, h7⟩ : Fin 7) ≠ c0_7 := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
          have hsub : (Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c) ⊆
              Ext.filter fun D => ∃ A : ↑L3, A.1 = D ∧ c3 A = ⟨c.1, h7⟩ := fun D hD => by
            obtain ⟨hDE, _, hDL3, hDc⟩ := mem_filter.mp hD
            exact mem_filter.mpr ⟨hDE, ⟨D, hDL3⟩, rfl, Fin.ext (by simpa [c8] using congrArg Fin.val hDc)⟩
          have h1 := (card_le_card hsub).trans (hoth ⟨c.1, h7⟩ hne7); omega
        · have heq : c = c7 := Fin.ext (by dsimp only [c7]; have := c.2; omega)
          rw [heq, hw7]; omega
      · rw [if_pos rfl, hw_eq (Fin.castSucc c0_7) c0_7.2]
        have hsub : (Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = Fin.castSucc c0_7) ⊆
            Ext.filter fun D => ∃ A : ↑L3, A.1 = D ∧ c3 A = c0_7 := fun D hD => by
          obtain ⟨hDE, _, hDL3, hDc⟩ := mem_filter.mp hD
          exact mem_filter.mpr ⟨hDE, ⟨D, hDL3⟩, rfl, Fin.castSucc_injective 7 hDc⟩
        have h1 := (card_le_card hsub).trans (le_of_eq hc0_2); omega
      · intro _; refine ⟨hb2C, c0_7.2, ?_⟩
        rw [← hc0_2]; congr 1; ext D; simp only [mem_filter]
        constructor
        · rintro ⟨hDE, hDL3, hDc⟩; exact ⟨hDE, ⟨D, hDL3⟩, rfl, Fin.castSucc_injective 7 hDc⟩
        · rintro ⟨hDE, A, rfl, hAc⟩; exact ⟨hDE, A.2, congrArg Fin.castSucc hAc⟩
  obtain ⟨hf, c0, hhf_k1, hw_le4, hw_c0_if, hhf_true⟩ := hstruct_c0
  have hw_c0 : w c0 ≤ 5 := by split_ifs at hw_c0_if <;> omega
  have hb1Q1 : (b₁ ∩ Q).card = 1 := by
    have hdj : Disjoint (b₁ ∩ Q) (b₁ ∩ F) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (b₁ ∩ Q) ∪ (b₁ ∩ F) = b₁ := by ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ F <;> simp [hx]
    have := card_union_of_disjoint hdj; rw [hun, hb1c, hBF3 b₁ hb1C] at this; omega
  have hW_subQ : W ⊆ Q := by dsimp only [W]; split_ifs <;> exact sdiff_subset
  let m : ℕ := if b₂ ∈ C then 4 else 5
  have hWm : W.card = m := by
    dsimp only [W, m]
    by_cases hb2C : b₂ ∈ C
    · rw [if_pos hb2C, if_pos hb2C]
      have hb2Q1 : (b₂ ∩ Q).card = 1 := by
        have hdj : Disjoint (b₂ ∩ Q) (b₂ ∩ F) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        have hun : (b₂ ∩ Q) ∪ (b₂ ∩ F) = b₂ := by ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ F <;> simp [hx]
        have := card_union_of_disjoint hdj; rw [hun, hb2c, hBF3 b₂ hb2C] at this; omega
      have hdj12Q : Disjoint (b₁ ∩ Q) (b₂ ∩ Q) := by
        obtain ⟨x, hx⟩ := card_pos.mp (by
          by_contra h0; rw [Nat.not_lt, Nat.le_zero, card_eq_zero] at h0
          obtain ⟨y, hy⟩ := card_pos.mp (by rw [hBF3 b₁ hb1C]; omega : 0 < (b₁ ∩ F).card)
          have hy1 := (mem_inter.mp hy).1; have hyF := (mem_inter.mp hy).2
          have hyn2 : y ∉ b₂ := fun h => notMem_empty y (h0 ▸ mem_inter.mpr ⟨hy, mem_inter.mpr ⟨h, hyF⟩⟩)
          let Cy := (C.filter fun D => y ∈ D).erase b₁
          have hCy2 : Cy.card = 2 := by rw [card_erase_of_mem (mem_filter.mpr ⟨hb1C, hy1⟩), (mem_filter.mp hyF).2]
          have hcov2 : b₂ ∩ F ⊆ Cy.biUnion fun D => D ∩ b₂ := fun z hz => by
            have hz2 := (mem_inter.mp hz).1; have hzF := (mem_inter.mp hz).2
            obtain ⟨D, hDC, hyD, hzD⟩ := (fano_pair_covered_by_C L hlin C hCL hF7 hBF3).1 y hyF z hzF (fun h => hyn2 (h ▸ hz2))
            have hD1 : D ≠ b₁ := fun h => notMem_empty z (h0 ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h ▸ hzD, hzF⟩, hz⟩)
            exact mem_biUnion.mpr ⟨D, mem_erase.mpr ⟨hD1, mem_filter.mpr ⟨hDC, hyD⟩⟩, mem_inter.mpr ⟨hzD, hz2⟩⟩
          have hle2 : (b₂ ∩ F).card ≤ 2 := (card_le_card hcov2).trans (card_biUnion_le.trans (by
            calc ∑ D ∈ Cy, (D ∩ b₂).card ≤ ∑ _D ∈ Cy, 1 := sum_le_sum fun D hD => by
                  have hDC := (mem_filter.mp (mem_of_mem_erase hD)).1
                  exact hlin D (hCL_L hDC) b₂ hb2L (fun h => hyn2 (h ▸ (mem_filter.mp (mem_of_mem_erase hD)).2))
              _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hCy2]))
          have h3 : (b₂ ∩ F).card = 3 := hBF3 b₂ hb2C; omega : 0 < ((b₁ ∩ F) ∩ (b₂ ∩ F)).card)
        have hx1 := (mem_inter.mp (mem_inter.mp hx).1).1
        have hx2 := (mem_inter.mp (mem_inter.mp hx).2).1
        have hxF := (mem_inter.mp (mem_inter.mp hx).1).2
        refine disjoint_left.mpr fun q hq1 hq2 => ?_
        have hqx : q ≠ x := fun h => (mem_sdiff.mp (mem_inter.mp hq1).2).2 (h ▸ hxF)
        have hsub : ({q, x} : Block13) ⊆ b₁ ∩ b₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp hq1).1, (mem_inter.mp hq2).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx1, hx2⟩))
        have hle := (card_le_card hsub).trans (hlin b₁ hb1L b₂ hb2L hb12)
        rw [card_pair hqx] at hle; omega
      have hsd := card_sdiff_add_card_inter Q (b₁ ∪ b₂)
      have hint_eq : Q ∩ (b₁ ∪ b₂) = (b₁ ∩ Q) ∪ (b₂ ∩ Q) := by
        ext x; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hQ, h12⟩ => h12.imp (fun h => ⟨h, hQ⟩) (fun h => ⟨h, hQ⟩),
          fun h => h.elim (fun ⟨h1, hQ⟩ => ⟨hQ, Or.inl h1⟩) (fun ⟨h2, hQ⟩ => ⟨hQ, Or.inr h2⟩)⟩
      rw [hint_eq, card_union_of_disjoint hdj12Q, hb1Q1, hb2Q1] at hsd; omega
    · rw [if_neg hb2C, if_neg hb2C]
      have hsd := card_sdiff_add_card_inter Q b₁
      rw [inter_comm Q b₁, hb1Q1] at hsd; omega
  let eW : Fin m ≃ ↑W := (finCongr hWm.symm).trans W.equivFin.symm
  have hb2W_ge2 : b₂ ∉ C → 2 ≤ (b₂ ∩ W).card ∧ (W \ b₂).Nonempty := by
    intro hb2nC
    have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
    have hb2F1 : (b₂ ∩ F).card ≤ 1 := hDF1 b₂ hb2L3 hb2nC
    have hdj : Disjoint (b₂ ∩ Q) (b₂ ∩ F) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (b₂ ∩ Q) ∪ (b₂ ∩ F) = b₂ := by ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ F <;> simp [hx]
    have hb2Q_ge3 : 3 ≤ (b₂ ∩ Q).card := by have := card_union_of_disjoint hdj; rw [hun, hb2c] at this; omega
    have hW_eq : W = Q \ b₁ := if_neg hb2nC
    have hb2W_eq : b₂ ∩ W = (b₂ ∩ Q) \ (b₁ ∩ b₂) := by
      ext x; simp only [hW_eq, mem_inter, mem_sdiff]
      exact ⟨fun ⟨h2, hQ, hn1⟩ => ⟨⟨h2, hQ⟩, fun h => hn1 h.1⟩, fun ⟨⟨h2, hQ⟩, hn12⟩ => ⟨h2, hQ, fun h1 => hn12 ⟨h1, h2⟩⟩⟩
    have h12 : (b₁ ∩ b₂).card ≤ 1 := hlin b₁ hb1L b₂ hb2L hb12
    have hge2 : 2 ≤ (b₂ ∩ W).card := by
      have hsd := card_sdiff_add_card_inter (b₂ ∩ Q) (b₁ ∩ b₂)
      have hle : ((b₂ ∩ Q) ∩ (b₁ ∩ b₂)).card ≤ (b₁ ∩ b₂).card := card_le_card inter_subset_right
      rw [hb2W_eq]; omega
    have hne : (W \ b₂).Nonempty := by
      have hsd := card_sdiff_add_card_inter W b₂
      have hle : (W ∩ b₂).card ≤ 4 := (card_le_card inter_subset_right).trans (le_of_eq hb2c)
      have hW5 : W.card = 5 := by rw [hWm]; dsimp only [m]; rw [if_neg hb2nC]
      exact card_pos.mp (by omega)
    exact ⟨hge2, hne⟩
  let S_cand : Block13 := if b₂ ∈ C then W else W \ b₂
  have hScand_ne : S_cand.Nonempty := by
    by_cases h : b₂ ∈ C
    · simp only [S_cand, h, ↓reduceIte]
      exact card_pos.mp (by rw [hWm]; dsimp only [m]; rw [if_pos h]; omega)
    · simp only [S_cand, h, ↓reduceIte]
      exact (hb2W_ge2 h).2
  obtain ⟨s, hs_cand, hs_min⟩ := exists_min_image S_cand dExtF hScand_ne
  have hsW : s ∈ W := by
    by_cases h : b₂ ∈ C
    · simp only [S_cand, h, ↓reduceIte] at hs_cand; exact hs_cand
    · simp only [S_cand, h, ↓reduceIte] at hs_cand; exact (mem_sdiff.mp hs_cand).1
  have hs_nb2 : b₂ ∉ C → s ∉ b₂ := fun h => by
    dsimp only [S_cand] at hs_cand; rw [if_neg h] at hs_cand; exact (mem_sdiff.mp hs_cand).2
  let i_s : Fin m := eW.symm ⟨s, hsW⟩
  have his_val : (eW i_s).1 = s := by simp [i_s]
  let dF (i : Fin m) : ℕ := dExtF (eW i).1
  let need (i : Fin m) : ℕ := if i = i_s then 2 - dF i else 3 - dF i
  let eff (i : Fin m) : ℕ := min 1 (dF i)
  let NQF (u : Fin 13) : Block13 := F.filter fun f => ({u, f} : Block13) ∈ EQF
  let forbid8 (i : Fin m) : Finset (Fin 8) :=
    Finset.univ.filter fun c => (eW i).1 ∈ S c ∨ ∃ e ∈ EQQ, (eW i).1 ∈ e ∧ col e = c
  let af (i : Fin m) : Finset (Fin 8) :=
    if dF i = 2 ∧ i ≠ i_s then
      Finset.univ.filter fun c : Fin 8 => c.1 < 7 ∧ Disjoint (F \ NQF (eW i).1) (S c)
    else ∅
  let forbid8' (i : Fin m) : Finset (Fin 8) := forbid8 i ∪ af i
  have hNQF_card : ∀ u ∈ W, (NQF u).card = 7 - dExtF u := fun u huW => by
    have huQ := hW_subQ huW
    have huNotF := (mem_sdiff.mp huQ).2
    have hnoC : (C.filter fun b => u ∈ b).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro B hB; obtain ⟨hBC, huB⟩ := mem_filter.mp hB
      by_cases h1 : B = b₁
      · by_cases hC : b₂ ∈ C
        · simp only [W, hC, ↓reduceIte] at huW
          exact (mem_sdiff.mp huW).2 (mem_union_left _ (h1 ▸ huB))
        · simp only [W, hC, ↓reduceIte] at huW
          exact (mem_sdiff.mp huW).2 (h1 ▸ huB)
      · by_cases h2 : B = b₂
        · have hb2C : b₂ ∈ C := h2 ▸ hBC
          dsimp only [W] at huW; rw [if_pos hb2C] at huW
          exact (mem_sdiff.mp huW).2 (mem_union_right _ (h2 ▸ huB))
        · have hB3 : B.card ≤ 3 := hb3 B (hCL_L hBC) h1 h2
          have hBF3' : (B ∩ F).card = 3 := hBF3 B hBC
          have hBF_eq : B ∩ F = B := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact huNotF (mem_inter.mp (hBF_eq.symm ▸ huB)).2
    have hid2 := (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 u huQ).2
    rw [hnoC] at hid2
    have hbij : (NQF u).card = (EQF.filter fun e => u ∈ e).card := by
      have heq : EQF.filter (fun e => u ∈ e) = (NQF u).image fun f => ({u, f} : Block13) := by
        ext e; simp only [mem_filter, mem_image, NQF]
        constructor
        · rintro ⟨heEQF, hue⟩
          have he2 := (mem_filter.mp heEQF).2.1
          have hnotQ := (mem_filter.mp heEQF).2.2.1
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
          rcases (by simpa using hue : u = a ∨ u = b) with hu_eq | hu_eq
          · have hbF : b ∈ F := by
              by_contra h; apply hnotQ; intro z hz
              rcases (by simpa using hz : z = a ∨ z = b) with hza | hzb
              · rw [hza, ← hu_eq]; exact huQ
              · rw [hzb]; exact mem_sdiff.mpr ⟨mem_univ b, h⟩
            exact ⟨b, ⟨hbF, by rwa [hu_eq]⟩, by rw [hu_eq]⟩
          · have haF : a ∈ F := by
              by_contra h; apply hnotQ; intro z hz
              rcases (by simpa using hz : z = a ∨ z = b) with hza | hzb
              · rw [hza]; exact mem_sdiff.mpr ⟨mem_univ a, h⟩
              · rw [hzb, ← hu_eq]; exact huQ
            exact ⟨a, ⟨haF, by rwa [hu_eq, pair_comm]⟩, by rw [hu_eq, pair_comm]⟩
        · rintro ⟨f, ⟨_, hfEQF⟩, rfl⟩; exact ⟨hfEQF, mem_insert_self _ _⟩
      have hinj : Set.InjOn (fun f : Fin 13 => ({u, f} : Block13)) (NQF u : Set (Fin 13)) := fun f1 h1 f2 h2 hpair => by
        dsimp only at hpair
        have h1F := (mem_filter.mp (mem_coe.mp h1)).1
        have h1ne : f1 ≠ u := fun h => huNotF (h ▸ h1F)
        have hmem : f1 ∈ ({u, f2} : Block13) := by rw [← hpair]; exact mem_insert_of_mem (mem_singleton_self f1)
        rcases (by simpa using hmem : f1 = u ∨ f1 = f2) with h | h; exact absurd h h1ne; exact h
      rw [heq, card_image_of_injOn hinj]
    have hid2' : (EQF.filter fun e => u ∈ e).card + dExtF u + 3 * 0 = 7 := hid2
    rw [hbij]; omega
  have hforbid8_bd : ∀ i : Fin m,
      (forbid8 i).card + (if b₂ ∉ C ∧ (eW i).1 ∈ b₂ then 1 else 0) ≤ 5 ∧ dF i ≤ 5 := fun i => by
    let u := (eW i).1
    have huW : u ∈ W := (eW i).2
    have huQ : u ∈ Q := hW_subQ huW
    have hid1 := (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 u huQ).1
    have hnoC : ∀ B ∈ C, u ∉ B := fun B hBC huB => by
      by_cases h1 : B = b₁
      · by_cases hC : b₂ ∈ C
        · simp only [W, hC, ↓reduceIte] at huW
          exact (mem_sdiff.mp huW).2 (mem_union_left _ (h1 ▸ huB))
        · simp only [W, hC, ↓reduceIte] at huW
          exact (mem_sdiff.mp huW).2 (h1 ▸ huB)
      · by_cases h2 : B = b₂
        · have hb2C : b₂ ∈ C := h2 ▸ hBC
          dsimp only [W] at huW; rw [if_pos hb2C] at huW
          exact (mem_sdiff.mp huW).2 (mem_union_right _ (h2 ▸ huB))
        · have hB3 : B.card ≤ 3 := hb3 B (hCL_L hBC) h1 h2
          have hBF3' : (B ∩ F).card = 3 := hBF3 B hBC
          have hBF_eq : B ∩ F = B := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact (mem_sdiff.mp huQ).2 (mem_inter.mp (hBF_eq.symm ▸ huB)).2
    have hsub : forbid8 i ⊆
        ((Ext.filter fun D => u ∈ D).attach.image fun D => c8 ⟨D.1, (mem_sdiff.mp (mem_filter.mp D.2).1).1⟩) ∪
        ((EQQ.filter fun e => u ∈ e).image col) := fun c hc => by
      rcases (mem_filter.mp hc).2 with huS | ⟨e, heE, hue, rfl⟩
      · obtain ⟨D, hDF, huD⟩ := mem_biUnion.mp huS
        obtain ⟨hDL3, _, hDc⟩ := mem_filter.mp hDF
        have hDnC : D ∉ C := fun hDC => hnoC D hDC huD
        exact mem_union_left _ (mem_image.mpr ⟨⟨D, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hDL3, hDnC⟩, huD⟩⟩, mem_attach _ _, hDc⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨heE, hue⟩, rfl⟩)
    have hcard_le : (forbid8 i).card ≤ (Ext.filter fun D => u ∈ D).card + (EQQ.filter fun e => u ∈ e).card := by
      refine (card_le_card hsub).trans (card_union_le _ _ |>.trans (Nat.add_le_add ?_ card_image_le))
      exact card_image_le.trans (by rw [card_attach])
    have hd4_ge : (if b₂ ∉ C ∧ u ∈ b₂ then 1 else 0) ≤ (Ext.filter fun b => u ∈ b ∧ b.card = 4).card := by
      split_ifs with h
      · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb2L, by omega⟩, h.1⟩, h.2, hb2c⟩⟩
      · exact Nat.zero_le _
    have hdF_le : dF i ≤ (Ext.filter fun b => u ∈ b).card :=
      card_le_card fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩
    have hid1' : (EQQ.filter fun e => u ∈ e).card + (Ext.filter fun b => u ∈ b).card +
        (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card + (Ext.filter fun b => u ∈ b ∧ b.card = 4).card = 5 := hid1
    change (forbid8 i).card + (if b₂ ∉ C ∧ u ∈ b₂ then 1 else 0) ≤ 5 ∧ dF i ≤ 5
    omega
  have haf_le : ∀ i : Fin m, (af i).card ≤ if dF i = 2 ∧ i ≠ i_s then 2 else 0 := fun i => by
    dsimp only [af]; split_ifs with h
    · have hcard2 : (F \ NQF (eW i).1).card = 2 := by
        have hsd := card_sdiff_of_subset (show NQF (eW i).1 ⊆ F from filter_subset _ _)
        rw [hF7, hNQF_card _ (eW i).2] at hsd; dsimp only [dF] at h; omega
      obtain ⟨f1, f2, hf12, hfeq⟩ := card_eq_two.mp hcard2
      have hf1F : f1 ∈ F := (mem_sdiff.mp (hfeq.symm ▸ mem_insert_self _ _)).1
      have hf2F : f2 ∈ F := (mem_sdiff.mp (hfeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hsub : (Finset.univ.filter fun c : Fin 8 => c.1 < 7 ∧ Disjoint (F \ NQF (eW i).1) (S c)) ⊆
          Finset.univ.filter fun c : Fin 8 => c.1 < 7 ∧ f1 ∉ S c ∧ f2 ∉ S c := fun c hc => by
        obtain ⟨_, h7, hdj⟩ := mem_filter.mp hc
        rw [hfeq] at hdj
        exact mem_filter.mpr ⟨mem_univ c, h7,
          disjoint_left.mp hdj (mem_insert_self _ _),
          disjoint_left.mp hdj (mem_insert_of_mem (mem_singleton_self _))⟩
      exact (card_le_card hsub).trans (k8_fano_avoid2_le2 L hlin C hCL hF7 hBF3 c3 hc3_prop f1 f2 hf1F hf2F hf12)
    · simp
  have hfeas : ∀ i : Fin m, need i + (forbid8' i).card ≤ 8 := fun i => by
    have h1 := (hforbid8_bd i).1; have h2 := haf_le i
    have h3 : (forbid8' i).card ≤ (forbid8 i).card + (af i).card := card_union_le _ _
    dsimp only [need]; split_ifs at h1 h2 ⊢ <;> omega
  let L_list (e : Fin m × Fin 8) : Finset (Fin 13) := NQF (eW e.1).1 \ S e.2
  have hL_std : ∀ i c, c ∉ forbid8 i → c ∉ af i → 1 ≤ need i →
      min 6 (7 - w c) - eff i ≤ (L_list (i, c)).card := fun i c _ hnaf hnpos => by
    have hN := hNQF_card (eW i).1 (eW i).2
    have hsd : (L_list (i, c)).card + (NQF (eW i).1 ∩ S c).card = (NQF (eW i).1).card :=
      card_sdiff_add_card_inter _ _
    have hinter_le_w : (NQF (eW i).1 ∩ S c).card ≤ w c :=
      card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).1⟩
    by_cases hd2 : dF i = 2
    · have hnis : i ≠ i_s := by intro h; subst h; dsimp only [need] at hnpos; rw [if_pos rfl, hd2] at hnpos; omega
      by_cases h7 : c.1 < 7
      · have hnotdj : ¬ Disjoint (F \ NQF (eW i).1) (S c) := fun hdj => by
          apply hnaf; dsimp only [af]; rw [if_pos ⟨hd2, hnis⟩]; exact mem_filter.mpr ⟨mem_univ c, h7, hdj⟩
        rw [Finset.not_disjoint_iff] at hnotdj
        obtain ⟨f0, hf0_sd, hf0_S⟩ := hnotdj
        have hf0_F : f0 ∈ F := (mem_sdiff.mp hf0_sd).1
        have hf0_nN : f0 ∉ NQF (eW i).1 := (mem_sdiff.mp hf0_sd).2
        have hsub_er : NQF (eW i).1 ∩ S c ⊆ (S c ∩ F).erase f0 := fun x hx =>
          mem_erase.mpr ⟨fun h => hf0_nN (h ▸ (mem_inter.mp hx).1),
            mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).1⟩⟩
        have hlt_w : (NQF (eW i).1 ∩ S c).card ≤ w c - 1 :=
          (card_le_card hsub_er).trans (le_of_eq (card_erase_of_mem (mem_inter.mpr ⟨hf0_S, hf0_F⟩)))
        have hwpos : 1 ≤ w c := card_pos.mpr ⟨f0, mem_inter.mpr ⟨hf0_S, hf0_F⟩⟩
        dsimp only [eff, dF] at hd2 ⊢; omega
      · have hc7 : c = c7 := Fin.ext (by dsimp only [c7]; have := c.2; omega)
        rw [hc7] at hinter_le_w hsd ⊢; rw [hw7] at hinter_le_w ⊢
        dsimp only [L_list, eff, dF] at hsd hd2 ⊢; omega
    · have hd_le1 : dF i ≤ 1 := by
        dsimp only [need] at hnpos; split_ifs at hnpos <;> omega
      dsimp only [L_list, eff, dF] at hsd hd_le1 ⊢; omega
  have hL_af : ∀ i c, dF i = 2 → c ∉ forbid8 i → c ∈ af i → 5 - w c ≤ (L_list (i, c)).card := fun i c hd2 _ _ => by
    have hN := hNQF_card (eW i).1 (eW i).2
    have hsd := card_sdiff_add_card_inter (NQF (eW i).1) (S c)
    have hinter_le_w : (NQF (eW i).1 ∩ S c).card ≤ w c :=
      card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).1⟩
    dsimp only [L_list, dF] at hd2 ⊢; omega
  -- Lexicographic minimizer (S_0, M_2) of (E1 S, |C7 S| - |M2|)!
  let ValidS (S_ : Fin m → Finset (Fin 8)) : Prop :=
    (∀ i, (S_ i).card = need i) ∧ (∀ i, Disjoint (S_ i) (forbid8' i))
  let load (S_ : Fin m → Finset (Fin 8)) (c : Fin 8) : ℕ :=
    (Finset.univ.filter fun i : Fin m => c ∈ S_ i).card + w c
  let E1 (S_ : Fin m → Finset (Fin 8)) : ℕ := ∑ c : Fin 8, (load S_ c) ^ 2
  let C7of (S_ : Fin m → Finset (Fin 8)) : Finset (Fin 8) :=
    Finset.univ.filter fun c : Fin 8 => c.1 < 7 ∧ load S_ c = 7
  let W0 : Finset (Fin m) := Finset.univ.filter fun i : Fin m => dF i = 0
  let ValidM (S_ : Fin m → Finset (Fin 8)) (M : Finset (Fin m × Fin 8)) : Prop :=
    (∀ e ∈ M, e.2 ∈ S_ e.1) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
    (∀ e ∈ M, e.1 ∈ W0) ∧ (∀ e ∈ M, e.2 ∈ C7of S_)
  have hexS : ∃ S_, ValidS S_ := by
    have h1 : ∀ i : Fin m, ∃ Si : Finset (Fin 8), Si.card = need i ∧ Disjoint Si (forbid8' i) := fun i => by
      have hcard : need i ≤ (Finset.univ \ forbid8' i).card := by
        have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 8)) (forbid8' i)
        rw [univ_inter, card_univ, Fintype.card_fin] at hsd
        have := hfeas i; omega
      obtain ⟨Si, hsub, hsc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨Si, hsc, Finset.disjoint_left.mpr fun c hc hcf => (mem_sdiff.mp (hsub hc)).2 hcf⟩
    choose S_ hSc hSd using h1
    exact ⟨S_, hSc, hSd⟩
  let P1 (e : ℕ) : Prop := ∃ S_, ValidS S_ ∧ E1 S_ = e
  have hexP1 : ∃ e, P1 e := by obtain ⟨S_, hS⟩ := hexS; exact ⟨E1 S_, S_, hS, rfl⟩
  let e1min := Nat.find hexP1
  have he1_le : ∀ S_, ValidS S_ → e1min ≤ E1 S_ := fun S_ hS => Nat.find_min' hexP1 ⟨S_, hS, rfl⟩
  let P2 (d : ℕ) : Prop := ∃ (S_ : Fin m → Finset (Fin 8)) (M : Finset (Fin m × Fin 8)),
    ValidS S_ ∧ E1 S_ = e1min ∧ ValidM S_ M ∧ (C7of S_).card - M.card = d
  have hexP2 : ∃ d, P2 d := by
    obtain ⟨S_, hS, hE⟩ := Nat.find_spec hexP1
    exact ⟨(C7of S_).card, S_, ∅, hS, hE, ⟨fun _ h => absurd h (notMem_empty _),
      fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
      fun _ h => absurd h (notMem_empty _)⟩, by simp⟩
  obtain ⟨S_0, M_2, hS0_val, hS0_E1, hM2_val, hM2_def⟩ := Nat.find_spec hexP2
  have hM2_min : ∀ S' M', ValidS S' → E1 S' = e1min → ValidM S' M' →
      (C7of S_0).card - M_2.card ≤ (C7of S').card - M'.card := fun S' M' hS' hE' hM' =>
    hM2_def.symm ▸ Nat.find_min' hexP2 ⟨S', M', hS', hE', hM', rfl⟩
  have hM2_le_C7 : M_2.card ≤ (C7of S_0).card := by
    have hinj : Set.InjOn Prod.snd (M_2 : Set (Fin m × Fin 8)) := fun a ha b hb heq => by
      by_contra hne; exact (hM2_val.2.1 a (mem_coe.mp ha) b (mem_coe.mp hb) hne).2 heq
    have hsub : M_2.image Prod.snd ⊆ C7of S_0 := image_subset_iff.mpr hM2_val.2.2.2
    rw [← card_image_of_injOn hinj]; exact card_le_card hsub
  have hE1_drop : ∀ (S' : Fin m → Finset (Fin 8)) (c_hi c_lo : Fin 8),
      c_hi ≠ c_lo →
      1 ≤ (Finset.univ.filter fun i => c_hi ∈ S_0 i).card →
      (Finset.univ.filter fun i => c_hi ∈ S' i).card = (Finset.univ.filter fun i => c_hi ∈ S_0 i).card - 1 →
      (Finset.univ.filter fun i => c_lo ∈ S' i).card = (Finset.univ.filter fun i => c_lo ∈ S_0 i).card + 1 →
      (∀ c : Fin 8, c ≠ c_hi → c ≠ c_lo →
        (Finset.univ.filter fun i => c ∈ S' i).card = (Finset.univ.filter fun i => c ∈ S_0 i).card) →
      (load S_0 c_lo + 2 ≤ load S_0 c_hi → E1 S' < E1 S_0) ∧
      (load S_0 c_lo + 1 = load S_0 c_hi → E1 S' = E1 S_0) := by
    intro S' c_hi c_lo hne hpos hhi hlo hoth
    have hsum_eq : ∀ f : Fin 8 → ℕ,
        ∑ c : Fin 8, f c = f c_hi + f c_lo + ∑ c ∈ (Finset.univ.erase c_hi).erase c_lo, f c := fun f => by
      rw [← add_sum_erase _ _ (mem_univ c_hi),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ c_lo⟩), add_assoc]
    have hrest : ∑ c ∈ (Finset.univ.erase c_hi).erase c_lo, (load S' c) ^ 2 =
        ∑ c ∈ (Finset.univ.erase c_hi).erase c_lo, (load S_0 c) ^ 2 :=
      sum_congr rfl fun c hc => by
        have h1 : c ≠ c_lo := (mem_erase.mp hc).1
        have h2 : c ≠ c_hi := (mem_erase.mp (mem_of_mem_erase hc)).1
        dsimp only [load]; rw [hoth c h2 h1]
    have hE' : E1 S' = (load S_0 c_hi - 1) ^ 2 + (load S_0 c_lo + 1) ^ 2 +
        ∑ c ∈ (Finset.univ.erase c_hi).erase c_lo, (load S_0 c) ^ 2 := by
      dsimp only [E1]; rw [hsum_eq, hrest]; congr 1
      have h1 : load S' c_hi = load S_0 c_hi - 1 := by dsimp only [load]; omega
      have h2 : load S' c_lo = load S_0 c_lo + 1 := by dsimp only [load]; omega
      rw [h1, h2]
    have hE0 : E1 S_0 = (load S_0 c_hi) ^ 2 + (load S_0 c_lo) ^ 2 +
        ∑ c ∈ (Finset.univ.erase c_hi).erase c_lo, (load S_0 c) ^ 2 := hsum_eq _
    constructor
    · intro hge; rw [hE', hE0]; have := sq_step_lt (load S_0 c_hi) (load S_0 c_lo) hge; omega
    · intro heq; rw [hE', hE0]; have := sq_step_eq (load S_0 c_hi) (load S_0 c_lo) heq; omega
  let StepW (c₁ c₂ : Fin 8) : Prop := ∃ i : Fin m, c₁ ∈ S_0 i ∧ c₂ ∉ S_0 i ∧ c₂ ∉ forbid8' i
  have hReach_closed : ∀ (Start : Finset (Fin 8)),
      let R := Finset.univ.filter fun c : Fin 8 => ∃ cs ∈ Start, Relation.ReflTransGen StepW cs c
      Start ⊆ R ∧
      (∀ c ∈ R, ∀ i : Fin m, c ∈ S_0 i → ∀ c' ∉ R, c' ∈ S_0 i ∨ c' ∈ forbid8' i) := fun Start => by
    intro R
    refine ⟨fun c hc => mem_filter.mpr ⟨mem_univ c, c, hc, Relation.ReflTransGen.refl⟩,
      fun c hcR i hci c' hc'nR => ?_⟩
    by_contra h; push Not at h
    obtain ⟨cs, hcs, hrt⟩ := (mem_filter.mp hcR).2
    exact hc'nR (mem_filter.mpr ⟨mem_univ c', cs, hcs, Relation.ReflTransGen.tail hrt ⟨i, hci, h.1, h.2⟩⟩)
  -- Call standalone k8_hcut_apply_aux!
  have hcut_apply := fun R hR1 hR7 hcut hAne =>
    k8_hcut_apply_aux L hlin hL3_le13 b₂ C hCL hC7 F Q rfl rfl hF7 hDF1 c3 hc3_prop
      hf c0 hhf_k1 w hw7 hw_eq hw_le4 hw_c0_if hw_c0 (fun h => ⟨(hhf_true h).1, (hhf_true h).2.1⟩)
      W hW_subQ m rfl hWm eW hb2W_ge2 s hsW hs_nb2 dExtF (fun _ => rfl) hs_min i_s his_val
      dF need (fun _ => rfl) (fun _ => rfl)
      forbid8 af hforbid8_bd haf_le
      (fun i D hDL3 huD hD => mem_filter.mpr ⟨mem_univ _, Or.inl
        (mem_biUnion.mpr ⟨D, mem_filter.mpr ⟨hDL3, hD, rfl⟩, huD⟩)⟩)
      S_0 hS0_val.1 hS0_val.2 R hR1 hR7 hcut hAne
  -- Theorem 1: load S_0 c ≤ 7 for EVERY c : Fin 8 (and a S_0 7 ≤ 5)!
  have hload7_le5 : (Finset.univ.filter fun i : Fin m => c7 ∈ S_0 i).card ≤ 5 := by
    have h1 : (Finset.univ.filter fun i : Fin m => c7 ∈ S_0 i).card ≤ m :=
      (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    have hm5 : m ≤ 5 := by dsimp only [m]; split_ifs <;> omega
    exact h1.trans hm5
  have hdC : ∀ c : Fin 8, load S_0 c ≤ 7 := fun c_hi => by
    by_contra hgt; push Not at hgt
    have hge8 : 8 ≤ load S_0 c_hi := hgt
    have hne7 : c_hi ≠ c7 := fun h => by rw [h] at hge8; dsimp only [load] at hge8; rw [hw7] at hge8; omega
    let R := Finset.univ.filter fun c : Fin 8 => Relation.ReflTransGen StepW c_hi c
    have hc_hiR : c_hi ∈ R := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
    have hcutR : ∀ c ∈ R, ∀ i : Fin m, c ∈ S_0 i → ∀ c' ∉ R, c' ∈ S_0 i ∨ c' ∈ forbid8' i := fun c hc i hci c' hc' => by
      by_contra h; push Not at h
      exact hc' (mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail (mem_filter.mp hc).2 ⟨i, hci, h.1, h.2⟩⟩)
    have hR_ge7 : ∀ c ∈ R, 7 ≤ load S_0 c := fun c hcR => by
      by_contra hlt; push Not at hlt
      obtain ⟨c0', c_end, S', hc0S, hcendT, hne', hS'c, hS'd, hpos', hhi', hlo', hoth', _, _⟩ :=
        k8_shift_to_target forbid8' need S_0 hS0_val.1 hS0_val.2 {c_hi} (fun x => load S_0 x ≤ 6)
          (fun x hx => by rw [mem_singleton.mp hx]; omega)
          ⟨c_hi, mem_singleton_self _, c, by omega, (mem_filter.mp hcR).2⟩
      have hc0_eq : c0' = c_hi := mem_singleton.mp hc0S
      rw [hc0_eq] at hne' hpos' hhi' hoth'
      have hdrop := (hE1_drop S' c_hi c_end hne' hpos' hhi' hlo' hoth').1 (by omega)
      have hle := he1_le S' ⟨hS'c, hS'd⟩
      omega
    have h7nR : c7 ∉ R := fun h => by
      have := hR_ge7 c7 h; dsimp only [load] at this; rw [hw7] at this; omega
    have hR_le7 : R.card ≤ 7 := by
      have hsub : R ⊆ Finset.univ.erase c7 := fun c hc => mem_erase.mpr ⟨fun h => h7nR (h ▸ hc), mem_univ c⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    have hR_ge1 : 1 ≤ R.card := card_pos.mpr ⟨c_hi, hc_hiR⟩
    have hAne : (Finset.univ.filter fun i : Fin m => (S_0 i ∩ R).Nonempty).Nonempty := by
      have hpos : 0 < (Finset.univ.filter fun i : Fin m => c_hi ∈ S_0 i).card := by
        dsimp only [load] at hge8
        have hwle : w c_hi ≤ 5 := by by_cases h : c_hi = c0; rw [h]; exact hw_c0; have := hw_le4 c_hi h; omega
        omega
      obtain ⟨i, hi⟩ := card_pos.mp hpos
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, c_hi, mem_inter.mpr ⟨(mem_filter.mp hi).2, hc_hiR⟩⟩⟩
    have hsum_ge : 7 * R.card + 1 ≤ ∑ c ∈ R, load S_0 c := by
      rw [← add_sum_erase _ _ hc_hiR]
      have hrest : 7 * (R.card - 1) ≤ ∑ c ∈ R.erase c_hi, load S_0 c := by
        calc 7 * (R.card - 1) = ∑ _c ∈ R.erase c_hi, 7 := by rw [sum_const, smul_eq_mul, mul_comm, card_erase_of_mem hc_hiR]
          _ ≤ ∑ c ∈ R.erase c_hi, load S_0 c := sum_le_sum fun c hc => hR_ge7 c (mem_of_mem_erase hc)
      omega
    have hbd := (hcut_apply R hR_ge1 hR_le7 hcutR hAne).1
    dsimp only [load] at hsum_ge; omega
  -- Theorem 2: Hall_U3 (every vertex in U3 = {i | need i = 3} has a matching M1 in G0 = {(i, c) | c ∈ S_0 i})!
  let G0 : Finset (Fin m × Fin 8) := Finset.univ.filter fun e => e.2 ∈ S_0 e.1
  have hG0_W : ∀ i : Fin m, (G0.filter fun e => e.1 = i).card = need i := fun i => by
    have heq : G0.filter (fun e => e.1 = i) = (S_0 i).image fun c => (i, c) := by
      ext e; simp only [G0, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨e.2, h1, rfl⟩
      · rintro ⟨c, hc, rfl⟩; exact ⟨hc, rfl⟩
    rw [heq, card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.snd h), hS0_val.1 i]
  have hG0_C : ∀ c : Fin 8, (G0.filter fun e => e.2 = c).card = (Finset.univ.filter fun i => c ∈ S_0 i).card := fun c => by
    have heq : G0.filter (fun e => e.2 = c) = (Finset.univ.filter fun i => c ∈ S_0 i).image fun i => (i, c) := by
      ext e; simp only [G0, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨e.1, h1, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, rfl⟩
    rw [heq, card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.fst h)]
  let U3 : Finset (Fin m) := Finset.univ.filter fun i => need i = 3
  have hU3_subW0 : U3 ⊆ W0 := fun i hi => by
    have h3 := (mem_filter.mp hi).2; dsimp only [need] at h3
    refine mem_filter.mpr ⟨mem_univ i, ?_⟩; split_ifs at h3 <;> omega
  have hHall_U3 : ∀ T : Finset ↑U3, T.card ≤ (T.biUnion fun i => S_0 i.1).card := fun T => by
    by_cases hT0 : T.card = 0
    · omega
    · by_cases hT3 : T.card ≤ 3
      · obtain ⟨i0, hi0⟩ := card_pos.mp (Nat.pos_of_ne_zero hT0)
        have h3 : (S_0 i0.1).card = 3 := (hS0_val.1 i0.1).trans (mem_filter.mp i0.2).2
        have hsub : S_0 i0.1 ⊆ T.biUnion fun i => S_0 i.1 := fun c hc => mem_biUnion.mpr ⟨i0, hi0, hc⟩
        exact hT3.trans (h3 ▸ card_le_card hsub)
      · have his_nU3 : i_s ∉ U3 := fun h => by have := (mem_filter.mp h).2; dsimp only [need] at this; rw [if_pos rfl] at this; omega
        have hT_le : T.card ≤ m - 1 := by
          have hsub : T.image Subtype.val ⊆ Finset.univ.erase i_s := image_subset_iff.mpr fun i _ =>
            mem_erase.mpr ⟨fun h => his_nU3 (h ▸ i.2), mem_univ _⟩
          have h1 := (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
          rwa [card_image_of_injOn (fun _ _ _ _ h => Subtype.ext h)] at h1
        have hb2nC : b₂ ∉ C := fun h => by have hm4 : m = 4 := if_pos h; omega
        have hm5 : m = 5 := if_neg hb2nC
        have hT4 : T.card = 4 := by omega
        have hT_eq : T.image Subtype.val = Finset.univ.erase i_s := eq_of_subset_of_card_le
          (image_subset_iff.mpr fun i _ => mem_erase.mpr ⟨fun h => his_nU3 (h ▸ i.2), mem_univ _⟩)
          (by rw [card_image_of_injOn (fun _ _ _ _ h => Subtype.ext h), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
        let N := T.biUnion fun i => S_0 i.1
        by_contra hlt; push Not at hlt
        obtain ⟨i0, hi0⟩ := card_pos.mp (by omega : 0 < T.card)
        have hN3 : N.card = 3 := by
          have h3 : (S_0 i0.1).card = 3 := (hS0_val.1 i0.1).trans (mem_filter.mp i0.2).2
          have hge : 3 ≤ N.card := h3 ▸ card_le_card (show S_0 i0.1 ⊆ N from fun c hc => mem_biUnion.mpr ⟨i0, hi0, hc⟩)
          change N.card < T.card at hlt; omega
        have hSi_eq : ∀ i : Fin m, i ≠ i_s → S_0 i = N := fun i hne => by
          have him : i ∈ T.image Subtype.val := hT_eq.symm ▸ mem_erase.mpr ⟨hne, mem_univ i⟩
          obtain ⟨i', hi'T, rfl⟩ := mem_image.mp him
          exact eq_of_subset_of_card_le (fun c hc => mem_biUnion.mpr ⟨i', hi'T, hc⟩)
            (by rw [hS0_val.1 i'.1, (mem_filter.mp i'.2).2, hN3])
        obtain ⟨u1, hu1⟩ := card_pos.mp (by have := (hb2W_ge2 hb2nC).1; omega : 0 < (b₂ ∩ W).card)
        have hu1b2 := (mem_inter.mp hu1).1; have hu1W := (mem_inter.mp hu1).2
        let i1 : Fin m := eW.symm ⟨u1, hu1W⟩
        have hi1_val : (eW i1).1 = u1 := by simp [i1]
        have hi1_ns : i1 ≠ i_s := fun h => hs_nb2 hb2nC (by rw [← his_val, ← h, hi1_val]; exact hu1b2)
        have hi1_U3 : i1 ∈ U3 := by
          have hm : i1 ∈ T.image Subtype.val := hT_eq.symm ▸ mem_erase.mpr ⟨hi1_ns, mem_univ i1⟩
          obtain ⟨i', _, hi'eq⟩ := mem_image.mp hm; exact hi'eq ▸ i'.2
        have hi1_dF0 : dF i1 = 0 := (mem_filter.mp (hU3_subW0 hi1_U3)).2
        have hf8_le4 : (forbid8' i1).card ≤ 4 := by
          have h1 := (hforbid8_bd i1).1; rw [hi1_val, if_pos ⟨hb2nC, hu1b2⟩] at h1
          have h2 : af i1 = ∅ := by dsimp only [af]; rw [if_neg (by omega)]
          dsimp only [forbid8']; rw [h2, union_empty]; omega
        have hex_c' : ∃ c' : Fin 8, c' ∉ N ∧ c' ∉ forbid8' i1 := by
          by_contra hall; push Not at hall
          have hsub : (Finset.univ : Finset (Fin 8)) ⊆ N ∪ forbid8' i1 := fun c _ => by
            by_cases h : c ∈ N; exact mem_union_left _ h; exact mem_union_right _ (hall c h)
          have hle := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_univ, Fintype.card_fin] at hle; omega
        obtain ⟨c', hc'nN, hc'nf⟩ := hex_c'
        have hc'_le5 : load S_0 c' ≤ 5 := by
          have ha_le1 : (Finset.univ.filter fun i => c' ∈ S_0 i).card ≤ 1 := by
            have hsub : (Finset.univ.filter fun i => c' ∈ S_0 i) ⊆ {i_s} := fun i hi => by
              by_contra hne; exact hc'nN ((hSi_eq i (fun h => hne (mem_singleton.mpr h))) ▸ (mem_filter.mp hi).2)
            exact (card_le_card hsub).trans (by simp)
          have hw4 : w c' ≤ 4 := by
            by_cases h0 : c' = c0; rw [h0]; rw [if_neg (by rw [hhf_k1 hb2nC]; decide)] at hw_c0_if; exact hw_c0_if
            exact hw_le4 c' h0
          dsimp only [load]; omega
        obtain ⟨c_hi, hc_hi⟩ := card_pos.mp (by
          by_cases h7 : c7 ∈ N; rw [card_erase_of_mem h7, hN3]; omega; rw [erase_eq_of_notMem h7, hN3]; omega :
          0 < (N.erase c7).card)
        have hc_hi_N := mem_of_mem_erase hc_hi
        have hc_hi_7 : c_hi.1 < 7 := by
          have hne := (mem_erase.mp hc_hi).1; have := c_hi.2
          by_contra hge; exact hne (Fin.ext (by dsimp only [c7]; omega))
        have hchi_ge7 : 7 ≤ load S_0 c_hi := by
          have ha_ge4 : 4 ≤ (Finset.univ.filter fun i => c_hi ∈ S_0 i).card := by
            have hsub : Finset.univ.erase i_s ⊆ Finset.univ.filter fun i => c_hi ∈ S_0 i := fun i hi =>
              mem_filter.mpr ⟨mem_univ i, (hSi_eq i (mem_erase.mp hi).1).symm ▸ hc_hi_N⟩
            have h1 := card_le_card hsub
            rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1; omega
          have hw3 := hw_ge3 c_hi hc_hi_7
          dsimp only [load]; omega
        let S' : Fin m → Finset (Fin 8) := fun i => if i = i1 then insert c' ((S_0 i1).erase c_hi) else S_0 i
        have hi1_in : c_hi ∈ S_0 i1 := (hSi_eq i1 hi1_ns).symm ▸ hc_hi_N
        have hi1_nin : c' ∉ S_0 i1 := (hSi_eq i1 hi1_ns).symm ▸ hc'nN
        have hS'val : ValidS S' := ⟨fun i => by
          dsimp only [S']; split_ifs with h
          · subst h; rw [card_insert_of_notMem (fun hm => hi1_nin (mem_of_mem_erase hm)), card_erase_of_mem hi1_in, hS0_val.1 i1]
            have : 1 ≤ (S_0 i1).card := card_pos.mpr ⟨c_hi, hi1_in⟩; rw [hS0_val.1 i1] at this; omega
          · exact hS0_val.1 i,
          fun i => by
            dsimp only [S']; split_ifs with h
            · subst h; exact disjoint_insert_left.mpr ⟨hc'nf, (hS0_val.2 i1).mono_left (erase_subset _ _)⟩
            · exact hS0_val.2 i⟩
        have hne_cc : c_hi ≠ c' := fun h => hc'nN (h ▸ hc_hi_N)
        have hdrop := (hE1_drop S' c_hi c' hne_cc
          (card_pos.mpr ⟨i1, mem_filter.mpr ⟨mem_univ _, hi1_in⟩⟩)
          (by
            have heq : (Finset.univ.filter fun i => c_hi ∈ S' i) = (Finset.univ.filter fun i => c_hi ∈ S_0 i).erase i1 := by
              ext i; simp only [S', mem_filter, mem_univ, true_and, mem_erase]
              by_cases h : i = i1; subst h; simp [hne_cc]; simp [h]
            exact (congrArg Finset.card heq).trans (card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hi1_in⟩)))
          (by
            have heq : (Finset.univ.filter fun i => c' ∈ S' i) = insert i1 (Finset.univ.filter fun i => c' ∈ S_0 i) := by
              ext i; simp only [S', mem_filter, mem_univ, true_and, mem_insert]
              by_cases h : i = i1; subst h; simp; simp [h]
            exact (congrArg Finset.card heq).trans (card_insert_of_notMem (fun hm => hi1_nin (mem_filter.mp hm).2)))
          (fun c h1 h2 => by
            exact congrArg Finset.card (by
              ext i; simp only [S', mem_filter, mem_univ, true_and]
              by_cases h : i = i1; subst h; simp [h1, h2]; simp [h]))).1 (by omega)
        have := he1_le S' hS'val; omega
  obtain ⟨f1, hf1_inj, hf1_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun i : ↑U3 => S_0 i.1)).mp hHall_U3
  let M_1 : Finset (Fin m × Fin 8) := U3.attach.image fun i => (i.1, f1 i)
  have hFinish_M0 : ∀ M0 : Finset (Fin m × Fin 8),
      M0 ⊆ G0 →
      (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) →
      (∀ e ∈ M0, eff e.1 = 0) →
      (∀ i : Fin m, (G0.filter fun e => e.1 = i).card = 3 → ∃ c : Fin 8, (i, c) ∈ M0) →
      (∀ c : Fin 8, c.1 < 7 → (G0.filter fun e => e.2 = c).card + w c = 7 → ∃ i : Fin m, (i, c) ∈ M0) →
      ∃ (s' : Fin 13) (MQF : Fin 8 → Finset Block13),
        s' ∈ W ∧ (∀ c, MQF c ⊆ EQF) ∧
        (∀ c, ∀ e₁ ∈ MQF c, ∀ e₂ ∈ MQF c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ c, ∀ e ∈ MQF c, Disjoint e (S c)) ∧
        (∀ c, ∀ e ∈ MQF c, ∀ e' ∈ EQQ, col e' = c → Disjoint e e') ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (MQF c₁) (MQF c₂)) ∧
        (∀ u ∈ W, ((EQF.filter fun e => u ∈ e) ∩ Finset.univ.biUnion MQF).card =
          if u = s' then 2 - dExtF u else 3 - dExtF u) := by
    intro M0 hM0sub hM0m hM0eff hM0U3 hM0C7
    obtain ⟨f_col, hfL, hfp⟩ := k8_color_sched_of_M0 G0 w hw7 hw_ge3 c0 hw_le4 hw_c0 eff
      (fun i => min_le_left _ _)
      (fun i => by rw [hG0_W i]; dsimp only [need, eff]; split_ifs <;> omega)
      (fun c => by rw [hG0_C c]; exact hdC c)
      (by rw [hG0_C c7]; exact hload7_le5)
      L_list
      (fun e he => by
        have hmem := (mem_filter.mp he).2
        have hnf := disjoint_left.mp (hS0_val.2 e.1) hmem
        have hpos : 1 ≤ need e.1 := by rw [← hS0_val.1 e.1]; exact card_pos.mpr ⟨e.2, hmem⟩
        exact hL_std e.1 e.2 (fun h => hnf (mem_union_left _ h)) (fun h => hnf (mem_union_right _ h)) hpos)
      M0 hM0sub hM0m hM0eff hM0U3 hM0C7
    obtain ⟨MQF, h1, h2, h3, h4, h5, h6⟩ := k8_mqf_of_proper_edge_color L F Q W hFdjQ hW_subQ eW S EQQ EQF
      (fun e he => (mem_filter.mp he).2.2) col forbid8
      (fun i c hnf => by
        simp only [forbid8, mem_filter, mem_univ, true_and, not_or, not_exists] at hnf
        exact ⟨hnf.1, fun e' he' he'c hue' => hnf.2 e' ⟨he', hue', he'c⟩⟩)
      NQF (fun _ _ => filter_subset _ _) (fun _ _ f hf => (mem_filter.mp hf).2)
      need G0 (fun e he h => disjoint_left.mp (hS0_val.2 e.1) (mem_filter.mp he).2 (mem_union_left _ h))
      hG0_W f_col hfL hfp
    refine ⟨s, MQF, hsW, h1, h2, h3, h4, h5, fun u huW => ?_⟩
    have h6' := h6 (eW.symm ⟨u, huW⟩)
    simp only [Equiv.apply_symm_apply] at h6'
    rw [h6']; dsimp only [need, dF]
    have hiff : eW.symm ⟨u, huW⟩ = i_s ↔ u = s := by
      constructor
      · intro h; have := congrArg (fun x => (eW x).1) h; simpa [his_val] using this
      · intro h; subst h; rfl
    simp [hiff]
  by_cases hM2_full : M_2.card = (C7of S_0).card
  · let G0_W0 := G0.filter fun e => e.1 ∈ W0
    have hM1_sub : M_1 ⊆ G0_W0 := image_subset_iff.mpr fun i _ =>
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf1_mem i⟩, hU3_subW0 i.2⟩
    have hM1_m : ∀ e₁ ∈ M_1, ∀ e₂ ∈ M_1, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := fun e1 h1 e2 h2 hne => by
      obtain ⟨i1, _, rfl⟩ := mem_image.mp h1; obtain ⟨i2, _, rfl⟩ := mem_image.mp h2
      have hi12 : i1 ≠ i2 := fun h => hne (by rw [h])
      exact ⟨fun h => hi12 (Subtype.ext h), fun h => hi12 (hf1_inj h)⟩
    have hM2_sub : M_2 ⊆ G0_W0 := fun e he =>
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hM2_val.1 e he⟩, hM2_val.2.2.1 e he⟩
    have hM2_cov : ∀ c ∈ C7of S_0, ∃ i : Fin m, (i, c) ∈ M_2 := fun c hc => by
      have hinj : Set.InjOn Prod.snd (M_2 : Set (Fin m × Fin 8)) := fun a ha b hb heq => by
        by_contra hne; exact (hM2_val.2.1 a (mem_coe.mp ha) b (mem_coe.mp hb) hne).2 heq
      have hsub : M_2.image Prod.snd ⊆ C7of S_0 := image_subset_iff.mpr hM2_val.2.2.2
      have heq : M_2.image Prod.snd = C7of S_0 :=
        eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, hM2_full])
      obtain ⟨e, heM, he2⟩ := mem_image.mp (heq.symm ▸ hc)
      exact ⟨e.1, (Prod.ext rfl he2.symm : (e.1, c) = e) ▸ heM⟩
    obtain ⟨M0, hM0sub, hM0m, hM0U3, hM0C7⟩ := mendelsohn_dulmage G0_W0 U3 (C7of S_0)
      M_1 hM1_sub hM1_m (fun i hi => ⟨f1 ⟨i, hi⟩, mem_image.mpr ⟨⟨i, hi⟩, mem_attach _ _, rfl⟩⟩)
      M_2 hM2_sub hM2_val.2.1 hM2_cov
    exact hFinish_M0 M0 (hM0sub.trans (filter_subset _ _)) hM0m
      (fun e he => by have h0 := (mem_filter.mp (mem_filter.mp (hM0sub he)).2).2; dsimp only [eff]; rw [h0]; rfl)
      (fun i h3 => hM0U3 i (mem_filter.mpr ⟨mem_univ i, by rw [← hG0_W i, h3]⟩))
      (fun c hc7 h7 => hM0C7 c (mem_filter.mpr ⟨mem_univ c, hc7, by dsimp only [load]; rw [← hG0_C c]; exact h7⟩))
  · have hM2_lt : M_2.card < (C7of S_0).card := by omega
    obtain ⟨T, hTne, hTsub, ⟨cu_unm, hcu_T, hcu_nM2⟩, hT_nbr, hT_swap⟩ := k8_alternating_tree G0 W0 (C7of S_0) M_2
      (fun e he => mem_filter.mpr ⟨mem_univ _, hM2_val.1 e he⟩)
      hM2_val.2.1 hM2_val.2.2.1 hM2_val.2.2.2
      (fun M' hM'G hM'm hM'W0 hM'C7 => by
        have h := hM2_min S_0 M' hS0_val hS0_E1 ⟨fun e he => (mem_filter.mp (hM'G he)).2, hM'm, hM'W0, hM'C7⟩
        have hM'le : M'.card ≤ (C7of S_0).card := by
          have hinj : Set.InjOn Prod.snd (M' : Set (Fin m × Fin 8)) := fun a ha b hb heq => by
            by_contra hne; exact (hM'm a (mem_coe.mp ha) b (mem_coe.mp hb) hne).2 heq
          rw [← card_image_of_injOn hinj]; exact card_le_card (image_subset_iff.mpr hM'C7)
        omega)
      hM2_lt
    let R_all := Finset.univ.filter fun c : Fin 8 => ∃ cs ∈ C7of S_0, Relation.ReflTransGen StepW cs c
    have hC7_subR : C7of S_0 ⊆ R_all := (hReach_closed (C7of S_0)).1
    have hcut_all : ∀ c ∈ R_all, ∀ i : Fin m, c ∈ S_0 i → ∀ c' ∉ R_all, c' ∈ S_0 i ∨ c' ∈ forbid8' i :=
      (hReach_closed (C7of S_0)).2
    have hRall_ge6 : ∀ c ∈ R_all, 6 ≤ load S_0 c := fun c hcR => by
      by_contra hlt; push Not at hlt
      obtain ⟨cs, hcsC7, hrt⟩ := (mem_filter.mp hcR).2
      obtain ⟨c0', c_end, S', hc0S, hcendT, hne', hS'c, hS'd, hpos', hhi', hlo', hoth', _, _⟩ :=
        k8_shift_to_target forbid8' need S_0 hS0_val.1 hS0_val.2 (C7of S_0) (fun x => load S_0 x ≤ 5)
          (fun x hx => by have := (mem_filter.mp hx).2.2; omega)
          ⟨cs, hcsC7, c, by omega, hrt⟩
      have h7 : load S_0 c0' = 7 := (mem_filter.mp hc0S).2.2
      have hdrop := (hE1_drop S' c0' c_end hne' hpos' hhi' hlo' hoth').1 (by omega)
      have := he1_le S' ⟨hS'c, hS'd⟩; omega
    have h7nRall : c7 ∉ R_all := fun h => by
      have := hRall_ge6 c7 h; dsimp only [load] at this; rw [hw7] at this; omega
    have hRall_le7 : R_all.card ≤ 7 := by
      have hsub : R_all ⊆ Finset.univ.erase c7 := fun c hc => mem_erase.mpr ⟨fun h => h7nRall (h ▸ hc), mem_univ c⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    have hRall_ge1 : 1 ≤ R_all.card := card_pos.mpr (hTne.mono (hTsub.trans hC7_subR))
    have hRall_Ane : (Finset.univ.filter fun i : Fin m => (S_0 i ∩ R_all).Nonempty).Nonempty := by
      obtain ⟨c, hcT⟩ := hTne
      have hcC7 := hTsub hcT
      have h7 := (mem_filter.mp hcC7).2.2
      have hwle5 : w c ≤ 5 := by by_cases h : c = c0; rw [h]; exact hw_c0; have := hw_le4 c h; omega
      obtain ⟨i, hi⟩ := card_pos.mp (by dsimp only [load] at h7; omega : 0 < (Finset.univ.filter fun i => c ∈ S_0 i).card)
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, c, mem_inter.mpr ⟨(mem_filter.mp hi).2, hC7_subR hcC7⟩⟩⟩
    have hsumRall_ge : 6 * R_all.card + (C7of S_0).card ≤ ∑ c ∈ R_all, load S_0 c := by
      have hsplit : ∑ c ∈ R_all, load S_0 c = ∑ c ∈ C7of S_0, load S_0 c + ∑ c ∈ R_all \ C7of S_0, load S_0 c := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hC7_subR]
      rw [hsplit]
      have h1 : ∑ c ∈ C7of S_0, load S_0 c = 7 * (C7of S_0).card := by
        calc _ = ∑ _c ∈ C7of S_0, 7 := sum_congr rfl fun c hc => (mem_filter.mp hc).2.2
          _ = 7 * (C7of S_0).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : 6 * (R_all.card - (C7of S_0).card) ≤ ∑ c ∈ R_all \ C7of S_0, load S_0 c := by
        calc _ = ∑ _c ∈ R_all \ C7of S_0, 6 := by rw [sum_const, smul_eq_mul, mul_comm, card_sdiff_of_subset hC7_subR]
          _ ≤ _ := sum_le_sum fun c hc => hRall_ge6 c (mem_sdiff.mp hc).1
      have hle := card_le_card hC7_subR; omega
    have hAll_res := hcut_apply R_all hRall_ge1 hRall_le7 hcut_all hRall_Ane
    let A_all := Finset.univ.filter fun i : Fin m => (S_0 i ∩ R_all).Nonempty
    let A0_all := A_all.filter fun i => dF i = 0
    let A1_all := A_all.filter fun i => dF i = 1
    have hC7_le3 : (C7of S_0).card ≤ 3 := by have := hAll_res.2.2.2.1; dsimp only [load] at hsumRall_ge; omega
    let VT : Finset (Fin m) := W0.filter fun i => ∃ c ∈ T, c ∈ S_0 i
    have hVT_lt : VT.card < T.card := by
      have hmap : ∀ i ∈ VT, ∃ c ∈ T, (i, c) ∈ M_2 := fun i hi => by
        obtain ⟨c, hcT, hci⟩ := (mem_filter.mp hi).2
        exact hT_nbr c hcT i (mem_filter.mp hi).1 (mem_filter.mpr ⟨mem_univ _, hci⟩)
      choose g hgT hgM using hmap
      have hginj : Set.InjOn (fun i : ↑VT => g i.1 i.2) (VT.attach : Set _) := fun a _ b _ heq => by
        by_contra hne
        exact (hM2_val.2.1 (a.1, g a.1 a.2) (hgM a.1 a.2) (b.1, g b.1 b.2) (hgM b.1 b.2)
          (fun h => hne (Subtype.ext (congrArg Prod.fst h)))).2 heq
      have hex_unm : ∃ cu ∈ T, cu ∉ VT.attach.image fun i => g i.1 i.2 :=
        ⟨cu_unm, hcu_T, fun h => by
          obtain ⟨i, _, hge⟩ := mem_image.mp h
          exact hcu_nM2 (mem_image.mpr ⟨(i.1, g i.1 i.2), hgM i.1 i.2, hge⟩)⟩
      obtain ⟨cu, hcuT, hcun⟩ := hex_unm
      have hsub : VT.attach.image (fun i => g i.1 i.2) ⊆ T.erase cu := image_subset_iff.mpr fun i _ =>
        mem_erase.mpr ⟨fun h => hcun (mem_image.mpr ⟨i, mem_attach _ _, h⟩), hgT i.1 i.2⟩
      have h1 := card_le_card hsub
      rw [card_image_of_injOn hginj, card_attach, card_erase_of_mem hcuT] at h1
      have := card_pos.mpr ⟨cu, hcuT⟩; omega
    have hT_eq_C7 : T = C7of S_0 := by
      by_contra hne_T
      have hT_lt_C7 : T.card < (C7of S_0).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hne_T⟩)
      have hC7_ge2 : 2 ≤ (C7of S_0).card := by have := card_pos.mpr hTne; omega
      have hA0_ge : (C7of S_0).card ≤ A0_all.card := by
        have hlt := hAll_res.2.1; dsimp only [load] at hsumRall_ge; dsimp only [A0_all, A_all] at *; omega
      by_cases hT1 : T.card = 1
      · obtain ⟨c_bad, hT_eq⟩ := card_eq_one.mp hT1
        have hVT0 : VT.card = 0 := by omega
        have hcb_C7 : c_bad ∈ C7of S_0 := hTsub (hT_eq.symm ▸ mem_singleton_self _)
        have hcb_7 : load S_0 c_bad = 7 := (mem_filter.mp hcb_C7).2.2
        have hcb_lt7 : c_bad.1 < 7 := (mem_filter.mp hcb_C7).2.1
        have hAct_dj_W0 : Disjoint (Finset.univ.filter fun i : Fin m => c_bad ∈ S_0 i) W0 :=
          disjoint_left.mpr fun i h1 h2 => by
            have : i ∈ VT := mem_filter.mpr ⟨h2, c_bad, hT_eq.symm ▸ mem_singleton_self _, (mem_filter.mp h1).2⟩
            rw [card_eq_zero.mp hVT0] at this; exact notMem_empty i this
        have hW0_ge2 : 2 ≤ W0.card := hC7_ge2.trans (hA0_ge.trans (card_le_card (fun i hi =>
          mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2⟩)))
        have hun_le : (Finset.univ.filter fun i : Fin m => c_bad ∈ S_0 i).card + W0.card ≤ m := by
          rw [← card_union_of_disjoint hAct_dj_W0]
          exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
        by_cases hb2C : b₂ ∈ C
        · have hm4 : m = 4 := if_pos hb2C
          have ha_le2 : (Finset.univ.filter fun i : Fin m => c_bad ∈ S_0 i).card ≤ 2 := by omega
          have hw5 : w c_bad = 5 := by
            dsimp only [load] at hcb_7
            have : w c_bad ≤ 5 := by by_cases h : c_bad = c0; rw [h]; exact hw_c0; have := hw_le4 c_bad h; omega
            omega
          have hcb_c0 : c_bad = c0 := by by_contra h; have := hw_le4 c_bad h; omega
          have hhf_t : hf = true := by
            by_contra h; have hf_f : hf = false := Bool.eq_false_iff.mpr h
            rw [hf_f] at hw_c0_if; simp at hw_c0_if; rw [hcb_c0] at hw5; omega
          obtain ⟨_, hc07, _⟩ := hhf_true hhf_t
          have hw5_eq := hw5
          rw [hcb_c0, hw_eq c0 hc07] at hw5_eq
          have h2F : (Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c0).card = 2 := by omega
          obtain ⟨D1, D2, hD12, hDeq⟩ := card_eq_two.mp h2F
          have hD1m := hDeq.symm ▸ mem_insert_self _ _
          have hD2m := hDeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          have h1L3 := (mem_filter.mp hD1m).2.2.1; have h1c := (mem_filter.mp hD1m).2.2.2
          have h2L3 := (mem_filter.mp hD2m).2.2.1; have h2c := (mem_filter.mp hD2m).2.2.2
          have hdj12 : Disjoint D1 D2 := disjoint_left.mpr fun x h1 h2 =>
            hc3_prop ⟨D1, h1L3⟩ ⟨D2, h2L3⟩ (fun h => hD12 (Subtype.mk.inj h))
              ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩ (Fin.castSucc_injective 7 (h1c.trans h2c.symm))
          have hDQ : ∀ D ∈ ({D1, D2} : Finset Block13), 2 ≤ (D ∩ Q).card := fun D hD => by
            have hDm := hDeq ▸ hD; have hDE := (mem_filter.mp hDm).1
            have hDF1' : (D ∩ F).card ≤ 1 := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2
            have hD3 := (mem_filter.mp (mem_sdiff.mp hDE).1).2
            have hdj : Disjoint (D ∩ Q) (D ∩ F) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
            have hun : (D ∩ Q) ∪ (D ∩ F) = D := by ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ F <;> simp [hx]
            have := card_union_of_disjoint hdj; rw [hun] at this; omega
          have hU4 : 4 ≤ ((D1 ∪ D2) ∩ Q).card := by
            rw [union_inter_distrib_right, card_union_of_disjoint (hdj12.mono inter_subset_left inter_subset_left)]
            have := hDQ D1 (mem_insert_self _ _); have := hDQ D2 (mem_insert_of_mem (mem_singleton_self _)); omega
          have hW4 : W.card = 4 := by rw [hWm, hm4]
          have hUW_ge2 : 2 ≤ ((D1 ∪ D2) ∩ W).card := by
            have hsd := card_sdiff_add_card_inter ((D1 ∪ D2) ∩ Q) (Q \ W)
            have hsub_W : ((D1 ∪ D2) ∩ Q) \ (Q \ W) ⊆ (D1 ∪ D2) ∩ W := fun x hx =>
              mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, by
                by_contra h; exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, h⟩)⟩
            have hQW2 : (Q \ W).card = 2 := by rw [card_sdiff_of_subset hW_subQ, hQ6, hW4]
            have : (((D1 ∪ D2) ∩ Q) ∩ (Q \ W)).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hQW2)
            have := card_le_card hsub_W; omega
          let B_hit : Finset (Fin m) := Finset.univ.filter fun i => (eW i).1 ∈ D1 ∪ D2
          have hBhit_ge2 : 2 ≤ B_hit.card := by
            have himg : B_hit.image (fun i => (eW i).1) = (D1 ∪ D2) ∩ W := by
              ext u; simp only [B_hit, mem_image, mem_filter, mem_univ, true_and, mem_inter]
              exact ⟨fun ⟨i, hi, heq⟩ => ⟨heq ▸ hi, heq ▸ (eW i).2⟩, fun ⟨hu1, huW⟩ => ⟨eW.symm ⟨u, huW⟩, by simpa using hu1, by simp⟩⟩
            rw [← himg, card_image_of_injOn (fun a _ b _ h => eW.injective (Subtype.ext h))] at hUW_ge2; exact hUW_ge2
          have hdj_B_W0 : Disjoint B_hit W0 := disjoint_left.mpr fun i h1 h2 => by
            have hd0 : dF i = 0 := (mem_filter.mp h2).2
            rcases mem_union.mp (mem_filter.mp h1).2 with hD1 | hD2
            · have : 0 < dF i := card_pos.mpr ⟨D1, mem_filter.mpr ⟨(mem_filter.mp hD1m).1, hD1, (mem_filter.mp hD1m).2.1⟩⟩; omega
            · have : 0 < dF i := card_pos.mpr ⟨D2, mem_filter.mpr ⟨(mem_filter.mp hD2m).1, hD2, (mem_filter.mp hD2m).2.1⟩⟩; omega
          have hdj_B_Act : Disjoint B_hit (Finset.univ.filter fun i : Fin m => c_bad ∈ S_0 i) :=
            disjoint_left.mpr fun i h1 h2 => by
              have huS : (eW i).1 ∈ S c_bad := by
                rw [hcb_c0]
                rcases mem_union.mp (mem_filter.mp h1).2 with hD1 | hD2
                · exact mem_biUnion.mpr ⟨D1, mem_filter.mpr ⟨h1L3, h1L3, h1c⟩, hD1⟩
                · exact mem_biUnion.mpr ⟨D2, mem_filter.mpr ⟨h2L3, h2L3, h2c⟩, hD2⟩
              exact disjoint_left.mp (hS0_val.2 i) (mem_filter.mp h2).2
                (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Or.inl huS⟩))
          have htot := card_le_card (subset_univ (B_hit ∪ (Finset.univ.filter fun i => c_bad ∈ S_0 i) ∪ W0))
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_B_W0, hAct_dj_W0⟩),
            card_union_of_disjoint hdj_B_Act, card_univ, Fintype.card_fin] at htot
          dsimp only [load] at hcb_7; omega
        · have hm5 : m = 5 := if_neg hb2C
          have hw4 : w c_bad ≤ 4 := by
            by_cases h0 : c_bad = c0; rw [h0]; rw [if_neg (by rw [hhf_k1 hb2C]; decide)] at hw_c0_if; exact hw_c0_if
            exact hw_le4 c_bad h0
          have ha3 : (Finset.univ.filter fun i : Fin m => c_bad ∈ S_0 i).card = 3 := by dsimp only [load] at hcb_7; omega
          have hw4eq : w c_bad = 4 := by dsimp only [load] at hcb_7; omega
          rw [hw_eq c_bad hcb_lt7] at hw4eq
          obtain ⟨D, hD⟩ := card_pos.mp (by omega : 0 < (Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c_bad).card)
          obtain ⟨hDE, hDnQ, hDL3, hDc⟩ := mem_filter.mp hD
          have hDQ2 : 2 ≤ (D ∩ Q).card := by
            have hDF1' : (D ∩ F).card ≤ 1 := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2
            have hD3 := (mem_filter.mp (mem_sdiff.mp hDE).1).2
            have hdj : Disjoint (D ∩ Q) (D ∩ F) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
            have hun : (D ∩ Q) ∪ (D ∩ F) = D := by ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ F <;> simp [hx]
            have := card_union_of_disjoint hdj; rw [hun] at this; omega
          have hDW_pos : 0 < (D ∩ W).card := by
            have hW5 : W.card = 5 := by rw [hWm, hm5]
            have hQW1 : (Q \ W).card = 1 := by rw [card_sdiff_of_subset hW_subQ, hQ6, hW5]
            have hsd := card_sdiff_add_card_inter (D ∩ Q) (Q \ W)
            have hsub_W : (D ∩ Q) \ (Q \ W) ⊆ D ∩ W := fun x hx =>
              mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, by
                by_contra h; exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, h⟩)⟩
            have : ((D ∩ Q) ∩ (Q \ W)).card ≤ 1 := (card_le_card inter_subset_right).trans (le_of_eq hQW1)
            have := card_le_card hsub_W; omega
          obtain ⟨u, hu⟩ := card_pos.mp hDW_pos
          let iu : Fin m := eW.symm ⟨u, (mem_inter.mp hu).2⟩
          have hiu_val : (eW iu).1 = u := by simp [iu]
          have hiu_nW0 : iu ∉ W0 := fun h => by
            have h0 : dF iu = 0 := (mem_filter.mp h).2
            have hpos : 0 < dF iu := card_pos.mpr ⟨D, mem_filter.mpr ⟨hDE, hiu_val.symm ▸ (mem_inter.mp hu).1, hDnQ⟩⟩
            omega
          have hiu_nAct : iu ∉ Finset.univ.filter fun i : Fin m => c_bad ∈ S_0 i := fun h => by
            have huS : (eW iu).1 ∈ S c_bad := mem_biUnion.mpr ⟨D, mem_filter.mpr ⟨hDL3, hDL3, hDc⟩, hiu_val.symm ▸ (mem_inter.mp hu).1⟩
            exact disjoint_left.mp (hS0_val.2 iu) (mem_filter.mp h).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Or.inl huS⟩))
          have hsub : (Finset.univ.filter fun i : Fin m => c_bad ∈ S_0 i) ∪ W0 ⊆ Finset.univ.erase iu :=
            union_subset (fun i hi => mem_erase.mpr ⟨fun h => hiu_nAct (h ▸ hi), mem_univ _⟩)
              (fun i hi => mem_erase.mpr ⟨fun h => hiu_nW0 (h ▸ hi), mem_univ _⟩)
          have hle := card_le_card hsub
          rw [card_union_of_disjoint hAct_dj_W0, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle
          omega
      · have hT2 : T.card = 2 := by have := card_pos.mpr hTne; omega
        have hC7_3 : (C7of S_0).card = 3 := by omega
        have hVT_le1 : VT.card ≤ 1 := by omega
        have hA1_0 : A1_all.card = 0 := hAll_res.2.2.2.2 (by dsimp only [load] at hsumRall_ge; omega)
        obtain ⟨c1, c2, hc12, hT_eq⟩ := card_eq_two.mp hT2
        have hc1C7 := hTsub (hT_eq.symm ▸ mem_insert_self _ _)
        have hc2C7 := hTsub (hT_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
        have hw12 : w c1 + w c2 ≤ if b₂ ∈ C then 9 else 8 := by
          by_cases hb2C : b₂ ∈ C
          · rw [if_pos hb2C]
            by_cases h1 : c1 = c0
            · have h2 : c2 ≠ c0 := fun h => hc12 (h1.trans h.symm)
              have := hw_le4 c2 h2; have := hw_c0; rw [h1]; omega
            · have := hw_le4 c1 h1
              have : w c2 ≤ 5 := by by_cases h2 : c2 = c0; rw [h2]; exact hw_c0; have := hw_le4 c2 h2; omega
              omega
          · rw [if_neg hb2C]
            have hle4 : ∀ c : Fin 8, w c ≤ 4 := fun c => by
              by_cases h0 : c = c0; rw [h0]; rw [if_neg (by rw [hhf_k1 hb2C]; decide)] at hw_c0_if; exact hw_c0_if
              exact hw_le4 c h0
            have := hle4 c1; have := hle4 c2; omega
        have ha12 : (Finset.univ.filter fun i => c1 ∈ S_0 i).card + (Finset.univ.filter fun i => c2 ∈ S_0 i).card =
            ∑ i ∈ A_all, (S_0 i ∩ T).card := by
          have h1 : ∑ c ∈ T, (Finset.univ.filter fun i => c ∈ S_0 i).card =
              ∑ i ∈ A_all, (S_0 i ∩ T).card := by
            simp_rw [card_filter]; rw [Finset.sum_comm]
            rw [← sum_subset (subset_univ A_all) (fun i _ hiA => by
              rw [sum_eq_zero]; intro c hcT; rw [if_neg]; intro hci
              exact hiA (mem_filter.mpr ⟨mem_univ i, c, mem_inter.mpr ⟨hci, hC7_subR (hTsub hcT)⟩⟩))]
            refine sum_congr rfl fun i _ => ?_
            have heq : S_0 i ∩ T = T.filter fun c => c ∈ S_0 i := by
              ext c; simp only [mem_inter, mem_filter]; exact and_comm
            rw [heq, card_filter]
          have h2 : ∑ c ∈ T, (Finset.univ.filter fun i => c ∈ S_0 i).card =
              (Finset.univ.filter fun i => c1 ∈ S_0 i).card + (Finset.univ.filter fun i => c2 ∈ S_0 i).card := by
            rw [hT_eq, sum_pair hc12]
          exact h2.symm.trans h1
        have ha12_le : ∑ i ∈ A_all, (S_0 i ∩ T).card ≤ 2 * VT.card + (A_all \ A0_all).card := by
          have hsplit : ∑ i ∈ A_all, (S_0 i ∩ T).card =
              ∑ i ∈ A0_all, (S_0 i ∩ T).card + ∑ i ∈ A_all \ A0_all, (S_0 i ∩ T).card := by
            rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset _ _)]
          rw [hsplit]
          refine Nat.add_le_add ?_ ?_
          · have hsub0 : A0_all.filter (fun i => (S_0 i ∩ T).Nonempty) ⊆ VT := fun i hi => by
              obtain ⟨hiA0, c, hc⟩ := mem_filter.mp hi
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hiA0).2⟩, c,
                (mem_inter.mp hc).2, (mem_inter.mp hc).1⟩
            rw [← sum_subset (filter_subset (fun i => (S_0 i ∩ T).Nonempty) A0_all) (fun i _ hni => by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
              exact hni (mem_filter.mpr ⟨‹i ∈ A0_all›, c, hc⟩))]
            calc _ ≤ ∑ _i ∈ A0_all.filter (fun i => (S_0 i ∩ T).Nonempty), 2 :=
                  sum_le_sum fun i _ => (card_le_card inter_subset_right).trans (le_of_eq hT2)
              _ = 2 * (A0_all.filter fun i => (S_0 i ∩ T).Nonempty).card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ 2 * VT.card := Nat.mul_le_mul_left 2 (card_le_card hsub0)
          · calc _ ≤ ∑ _i ∈ A_all \ A0_all, 1 := sum_le_sum fun i hi => by
                  have hiA := (mem_sdiff.mp hi).1
                  have hne0 : dF i ≠ 0 := fun h0 => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiA, h0⟩)
                  have hne1 : dF i ≠ 1 := fun h1 => by
                    have : i ∈ A1_all := mem_filter.mpr ⟨hiA, h1⟩
                    rw [card_eq_zero.mp hA1_0] at this; exact notMem_empty i this
                  have hpos : 1 ≤ need i := by rw [← hS0_val.1 i]; exact card_pos.mpr ((mem_filter.mp hiA).2.mono inter_subset_left)
                  have hneed1 : need i = 1 := by dsimp only [need] at hpos ⊢; split_ifs at hpos ⊢ <;> omega
                  exact (card_le_card inter_subset_left).trans (by rw [hS0_val.1 i, hneed1])
              _ = (A_all \ A0_all).card := by simp
        have hrem_le : (A_all \ A0_all).card ≤ if b₂ ∈ C then 1 else 2 := by
          rw [card_sdiff_of_subset (filter_subset _ _)]
          have hAle : A_all.card ≤ m := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
          have hm_eq : m = if b₂ ∈ C then 4 else 5 := rfl
          change A_all.card - A0_all.card ≤ _
          split_ifs at hm_eq ⊢ <;> omega
        have h71 := (mem_filter.mp hc1C7).2.2; have h72 := (mem_filter.mp hc2C7).2.2
        dsimp only [load] at h71 h72
        split_ifs at hw12 hrem_le <;> omega
    by_cases hA0_ge : (C7of S_0).card ≤ A0_all.card
    · have hex_unm : ∃ u_star ∈ A0_all, u_star ∉ M_2.image Prod.fst := by
        by_contra hall; push Not at hall
        have h1 := (card_le_card hall).trans card_image_le; omega
      obtain ⟨u_star, huA0, hu_unm⟩ := hex_unm
      let UnmW0 : Finset (Fin m) := W0 \ M_2.image Prod.fst
      let Target (c : Fin 8) : Prop := ∃ i ∈ UnmW0, c ∈ S_0 i
      have hdisj_T : ∀ c ∈ C7of S_0, ¬ Target c := fun c hc ⟨i, hiU, hci⟩ => by
        obtain ⟨c', _, hc'M⟩ := hT_nbr c (hT_eq_C7.symm ▸ hc) i (mem_sdiff.mp hiU).1 (mem_filter.mpr ⟨mem_univ _, hci⟩)
        exact (mem_sdiff.mp hiU).2 (mem_image.mpr ⟨(i, c'), hc'M, rfl⟩)
      obtain ⟨c_u, hcu⟩ := (mem_filter.mp (mem_filter.mp huA0).1).2
      obtain ⟨cs, hcsC7, hrt⟩ := (mem_filter.mp (mem_inter.mp hcu).2).2
      have hreach_T : ∃ cs ∈ C7of S_0, ∃ ct : Fin 8, Target ct ∧ Relation.ReflTransGen StepW cs ct :=
        ⟨cs, hcsC7, c_u, ⟨u_star, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp huA0).2⟩, hu_unm⟩,
          (mem_inter.mp hcu).1⟩, hrt⟩
      obtain ⟨c_drop, c_end, S', hc_dropC7, ⟨i_win, hiwinU, hiwin_end⟩, hne_de, hS'c, hS'd, hpos_d, hhi_d, hlo_d, hoth_d, hpres_C7, hpres_win⟩ :=
        k8_shift_to_target forbid8' need S_0 hS0_val.1 hS0_val.2 (C7of S_0) Target hdisj_T hreach_T
      have hcend_load6 : load S_0 c_end = 6 := by
        have hle7 := hdC c_end
        have hne7 : load S_0 c_end ≠ 7 := fun h7 => by
          by_cases hlt7 : c_end.1 < 7
          · exact hdisj_T c_end (mem_filter.mpr ⟨mem_univ _, hlt7, h7⟩) ⟨i_win, hiwinU, hiwin_end⟩
          · have heq : c_end = c7 := Fin.ext (by dsimp only [c7]; have := c_end.2; omega)
            rw [heq] at h7; dsimp only [load] at h7; rw [hw7] at h7; omega
        have hge6 : 6 ≤ load S_0 c_end := by
          by_contra hlt6
          have h7 : load S_0 c_drop = 7 := (mem_filter.mp hc_dropC7).2.2
          have hlt6' : load S_0 c_end + 2 ≤ load S_0 c_drop := by
            rw [h7]; exact Nat.add_le_add_right (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt6)) 2
          have hdrop := (hE1_drop S' c_drop c_end hne_de hpos_d hhi_d hlo_d hoth_d).1 hlt6'
          have hle := he1_le S' ⟨hS'c, hS'd⟩
          rw [← hS0_E1] at hle
          exact absurd hdrop (Nat.not_lt.mpr hle)
        omega
      have hcend_lt7 : c_end.1 < 7 := by
        by_contra hge
        have heq : c_end = c7 := Fin.ext (by dsimp only [c7]; have := c_end.2; omega)
        rw [heq] at hcend_load6; dsimp only [load] at hcend_load6; rw [hw7] at hcend_load6; omega
      have hS'_E1 : E1 S' = e1min := by
        have hE1_eq : E1 S' = E1 S_0 :=
          (hE1_drop S' c_drop c_end hne_de hpos_d hhi_d hlo_d hoth_d).2
            (by rw [(mem_filter.mp hc_dropC7).2.2, hcend_load6])
        rw [hE1_eq, hS0_E1]
      have hC7'_eq : C7of S' = insert c_end ((C7of S_0).erase c_drop) := by
        ext c; simp only [C7of, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
        by_cases hcd : c = c_drop
        · subst hcd; have h7 := (mem_filter.mp hc_dropC7).2.2
          dsimp only [load] at h7 ⊢; rw [hhi_d]; constructor
          · rintro ⟨_, h⟩; omega
          · rintro (h | ⟨h, _⟩); exact absurd h hne_de; exact absurd rfl h
        · by_cases hce : c = c_end
          · subst hce; dsimp only [load] at hcend_load6 ⊢; rw [hlo_d]
            exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hcend_lt7, by omega⟩⟩
          · dsimp only [load]; rw [hoth_d c hcd hce]
            exact ⟨fun h => Or.inr ⟨hcd, h⟩, fun h => (h.resolve_left hce).2⟩
      have hcend_nC7 : c_end ∉ C7of S_0 := fun h => by have := (mem_filter.mp h).2.2; omega
      have hC7'_card : (C7of S').card = (C7of S_0).card := by
        rw [hC7'_eq, card_insert_of_notMem (fun h => hcend_nC7 (mem_of_mem_erase h)), card_erase_of_mem hc_dropC7]
        have := card_pos.mpr ⟨c_drop, hc_dropC7⟩; omega
      obtain ⟨M2', hM2'G, hM2'm, hM2'W0, hM2'C7, hM2'c, hM2'fst, hcdrop_unm⟩ :=
        hT_swap c_drop (hT_eq_C7.symm ▸ hc_dropC7)
      have hiwin_S' : c_end ∈ S' i_win := hpres_win i_win hiwin_end fun c _ hnT hci => hnT ⟨i_win, hiwinU, hci⟩
      have hiwin_nM2' : i_win ∉ M2'.image Prod.fst := hM2'fst.symm ▸ (mem_sdiff.mp hiwinU).2
      have hM2'_in_S' : ∀ e ∈ M2', e.2 ∈ S' e.1 := fun e he => by
        have hne : e.2 ≠ c_drop := fun h => hcdrop_unm (mem_image.mpr ⟨e, he, h⟩)
        exact hpres_C7 e.1 e.2 (hM2'C7 e he) hne (mem_filter.mp (hM2'G he)).2
      let M_big := insert (i_win, c_end) M2'
      have hMbig_val : ValidM S' M_big := by
        refine ⟨fun e he => ?_, fun e1 h1 e2 h2 hne => ?_, fun e he => ?_, fun e he => ?_⟩
        · rcases mem_insert.mp he with rfl | he'; exact hiwin_S'; exact hM2'_in_S' e he'
        · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact ⟨fun h => hiwin_nM2' (mem_image.mpr ⟨e2, h2', h.symm⟩),
              fun h => hcend_nC7 ((by simpa using h : c_end = e2.2) ▸ hM2'C7 e2 h2')⟩
          · exact ⟨fun h => hiwin_nM2' (mem_image.mpr ⟨e1, h1', h⟩),
              fun h => hcend_nC7 ((by simpa using h.symm : c_end = e1.2) ▸ hM2'C7 e1 h1')⟩
          · exact hM2'm e1 h1' e2 h2' hne
        · rcases mem_insert.mp he with rfl | he'; exact (mem_sdiff.mp hiwinU).1; exact hM2'W0 e he'
        · rcases mem_insert.mp he with rfl | he'
          · rw [hC7'_eq]; exact mem_insert_self _ _
          · rw [hC7'_eq]; exact mem_insert_of_mem (mem_erase.mpr
              ⟨fun h => hcdrop_unm (mem_image.mpr ⟨e, he', h⟩), hM2'C7 e he'⟩)
      have hMbig_card : M_big.card = M_2.card + 1 := by
        rw [card_insert_of_notMem (fun h => hiwin_nM2' (mem_image.mpr ⟨(i_win, c_end), h, rfl⟩)), hM2'c]
      have hmin_viol := hM2_min S' M_big ⟨hS'c, hS'd⟩ hS'_E1 hMbig_val
      rw [hC7'_card, hMbig_card] at hmin_viol; omega
    · have hC7_1 : (C7of S_0).card = 1 := by
        have hlt := hAll_res.2.1; dsimp only [load] at hsumRall_ge; dsimp only [A0_all, A_all] at *
        have := card_pos.mpr (hTne.mono hTsub); omega
      have hA0_0 : A0_all.card = 0 := by omega
      obtain ⟨hb2C, hR1, hA1_0, his_nA⟩ := hAll_res.2.2.1 hA0_0 (by dsimp only [load] at hsumRall_ge; omega)
      obtain ⟨c_star, hR_eq⟩ := card_eq_one.mp hR1
      have hC7_eq : C7of S_0 = {c_star} := eq_of_subset_of_card_le (hR_eq ▸ hC7_subR) (by rw [card_singleton, hC7_1])
      have hcs_load7 : load S_0 c_star = 7 := (mem_filter.mp (hC7_eq.symm ▸ mem_singleton_self _)).2.2
      have hcs_lt7 : c_star.1 < 7 := (mem_filter.mp (hC7_eq.symm ▸ mem_singleton_self _)).2.1
      have hA_eq_cs : A_all = Finset.univ.filter fun i : Fin m => c_star ∈ S_0 i := by
        ext i; simp only [A_all, hR_eq, mem_filter, mem_univ, true_and, Finset.Nonempty, mem_inter, mem_singleton]
        exact ⟨fun ⟨c, h1, h2⟩ => h2 ▸ h1, fun h => ⟨c_star, h, rfl⟩⟩
      have hA_d2 : ∀ i : Fin m, c_star ∈ S_0 i → dF i = 2 ∧ i ≠ i_s := fun i hi => by
        have hiA : i ∈ A_all := hA_eq_cs.symm ▸ mem_filter.mpr ⟨mem_univ i, hi⟩
        have hnis : i ≠ i_s := fun h => his_nA (h ▸ hiA)
        have hne0 : dF i ≠ 0 := fun h0 => by
          have : i ∈ A0_all := mem_filter.mpr ⟨hiA, h0⟩; rw [card_eq_zero.mp hA0_0] at this; exact notMem_empty i this
        have hne1 : dF i ≠ 1 := fun h1 => by
          have : i ∈ A1_all := mem_filter.mpr ⟨hiA, h1⟩
          dsimp only [A1_all, A_all] at this; rw [card_eq_zero.mp hA1_0] at this; exact notMem_empty i this
        have hpos : 1 ≤ need i := by rw [← hS0_val.1 i]; exact card_pos.mpr ⟨c_star, hi⟩
        dsimp only [need] at hpos; rw [if_neg hnis] at hpos; exact ⟨by omega, hnis⟩
      have hA_af2 : ∀ i : Fin m, c_star ∈ S_0 i → 2 ≤ (af i \ forbid8 i).card := fun i hi => by
        have hsub : Finset.univ.erase c_star ⊆ forbid8 i ∪ (af i \ forbid8 i) := fun c hc => by
          have hcnR : c ∉ R_all := fun h => (mem_erase.mp hc).1 (mem_singleton.mp (hR_eq ▸ h))
          rcases hcut_all c_star (hR_eq.symm ▸ mem_singleton_self _) i hi c hcnR with hS | hF
          · exfalso
            have h1 : (S_0 i).card = 1 := by
              rw [hS0_val.1 i]; dsimp only [need]; rw [if_neg (hA_d2 i hi).2, (hA_d2 i hi).1]
            exact (mem_erase.mp hc).1 (Finset.card_le_one.mp (le_of_eq h1) c hS c_star hi)
          · by_cases hf8 : c ∈ forbid8 i
            · exact mem_union_left _ hf8
            · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp hF).resolve_left hf8, hf8⟩)
        have h7 : 7 ≤ (forbid8 i).card + (af i \ forbid8 i).card := by
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
        have h5 := (hforbid8_bd i).1; omega
      have hA_af_nc : ∀ i : Fin m, c_star ∈ S_0 i → c_star ∉ af i := fun i hi haf =>
        disjoint_left.mp (hS0_val.2 i) hi (mem_union_right _ haf)
      have hw5_hit : w c_star = 5 → ∀ i : Fin m, c_star ∉ S_0 i → 1 ≤ dF i ∧ c_star ∈ forbid8 i := by
        intro hw5
        have hcs_c0 : c_star = c0 := by by_contra h; have := hw_le4 c_star h; omega
        have hhf_t : hf = true := by
          by_contra h; have hf_f : hf = false := Bool.eq_false_iff.mpr h
          rw [hf_f] at hw_c0_if; simp at hw_c0_if; rw [hcs_c0] at hw5; omega
        obtain ⟨_, hc07, _⟩ := hhf_true hhf_t
        have hw5' := hw5; rw [hcs_c0, hw_eq c0 hc07] at hw5'
        have h2F : (Ext.filter fun D => ¬ D ⊆ Q ∧ ∃ hD : D ∈ L3, c8 ⟨D, hD⟩ = c0).card = 2 := by omega
        obtain ⟨D1, D2, hD12, hDeq⟩ := card_eq_two.mp h2F
        have hD1m := hDeq.symm ▸ mem_insert_self _ _
        have hD2m := hDeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        have h1L3 := (mem_filter.mp hD1m).2.2.1; have h1c := (mem_filter.mp hD1m).2.2.2
        have h2L3 := (mem_filter.mp hD2m).2.2.1; have h2c := (mem_filter.mp hD2m).2.2.2
        have hdj12 : Disjoint D1 D2 := disjoint_left.mpr fun x h1 h2 =>
          hc3_prop ⟨D1, h1L3⟩ ⟨D2, h2L3⟩ (fun h => hD12 (Subtype.mk.inj h))
            ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩ (Fin.castSucc_injective 7 (h1c.trans h2c.symm))
        have hDQ : ∀ D ∈ ({D1, D2} : Finset Block13), 2 ≤ (D ∩ Q).card := fun D hD => by
          have hDm := hDeq ▸ hD; have hDE := (mem_filter.mp hDm).1
          have hDF1' : (D ∩ F).card ≤ 1 := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2
          have hD3 := (mem_filter.mp (mem_sdiff.mp hDE).1).2
          have hdj : Disjoint (D ∩ Q) (D ∩ F) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
          have hun : (D ∩ Q) ∪ (D ∩ F) = D := by ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ F <;> simp [hx]
          have := card_union_of_disjoint hdj; rw [hun] at this; omega
        have hU4 : 4 ≤ ((D1 ∪ D2) ∩ Q).card := by
          rw [union_inter_distrib_right, card_union_of_disjoint (hdj12.mono inter_subset_left inter_subset_left)]
          have := hDQ D1 (mem_insert_self _ _); have := hDQ D2 (mem_insert_of_mem (mem_singleton_self _)); omega
        have hm4 : m = 4 := if_pos hb2C
        have hW4 : W.card = 4 := by rw [hWm, hm4]
        have hUW_ge2 : 2 ≤ ((D1 ∪ D2) ∩ W).card := by
          have hsd := card_sdiff_add_card_inter ((D1 ∪ D2) ∩ Q) (Q \ W)
          have hsub_W : ((D1 ∪ D2) ∩ Q) \ (Q \ W) ⊆ (D1 ∪ D2) ∩ W := fun x hx =>
            mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, by
              by_contra h; exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, h⟩)⟩
          have hQW2 : (Q \ W).card = 2 := by rw [card_sdiff_of_subset hW_subQ, hQ6, hW4]
          have : (((D1 ∪ D2) ∩ Q) ∩ (Q \ W)).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hQW2)
          have := card_le_card hsub_W; omega
        let B_hit : Finset (Fin m) := Finset.univ.filter fun i => (eW i).1 ∈ D1 ∪ D2
        have hBhit_ge2 : 2 ≤ B_hit.card := by
          have himg : B_hit.image (fun i => (eW i).1) = (D1 ∪ D2) ∩ W := by
            ext u; simp only [B_hit, mem_image, mem_filter, mem_univ, true_and, mem_inter]
            exact ⟨fun ⟨i, hi, heq⟩ => ⟨heq ▸ hi, heq ▸ (eW i).2⟩, fun ⟨hu1, huW⟩ => ⟨eW.symm ⟨u, huW⟩, by simpa using hu1, by simp⟩⟩
          rw [← himg, card_image_of_injOn (fun a _ b _ h => eW.injective (Subtype.ext h))] at hUW_ge2; exact hUW_ge2
        have hBhit_sub : B_hit ⊆ Finset.univ \ A_all := fun i hi => mem_sdiff.mpr ⟨mem_univ i, fun hiA => by
          have hcsS := (mem_filter.mp (hA_eq_cs ▸ hiA)).2
          have huS : (eW i).1 ∈ S c_star := by
            rw [hcs_c0]; rcases mem_union.mp (mem_filter.mp hi).2 with h1 | h2
            · exact mem_biUnion.mpr ⟨D1, mem_filter.mpr ⟨h1L3, h1L3, h1c⟩, h1⟩
            · exact mem_biUnion.mpr ⟨D2, mem_filter.mpr ⟨h2L3, h2L3, h2c⟩, h2⟩
          exact disjoint_left.mp (hS0_val.2 i) hcsS (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Or.inl huS⟩))⟩
        have hA2 : A_all.card = 2 := by rw [hA_eq_cs]; dsimp only [load] at hcs_load7; omega
        have hBhit_eq : B_hit = Finset.univ \ A_all := eq_of_subset_of_card_le hBhit_sub
          (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
        intro i hni
        have hiB : i ∈ B_hit := by
          rw [hBhit_eq]; exact mem_sdiff.mpr ⟨mem_univ i, fun hiA => by rw [hA_eq_cs] at hiA; exact hni (mem_filter.mp hiA).2⟩
        have hu12 := (mem_filter.mp hiB).2
        refine ⟨?_, mem_filter.mpr ⟨mem_univ _, Or.inl ?_⟩⟩
        · rcases mem_union.mp hu12 with h1 | h2
          · exact card_pos.mpr ⟨D1, mem_filter.mpr ⟨(mem_filter.mp hD1m).1, h1, (mem_filter.mp hD1m).2.1⟩⟩
          · exact card_pos.mpr ⟨D2, mem_filter.mpr ⟨(mem_filter.mp hD2m).1, h2, (mem_filter.mp hD2m).2.1⟩⟩
        · rw [hcs_c0]; rcases mem_union.mp hu12 with h1 | h2
          · exact mem_biUnion.mpr ⟨D1, mem_filter.mpr ⟨h1L3, h1L3, h1c⟩, h1⟩
          · exact mem_biUnion.mpr ⟨D2, mem_filter.mpr ⟨h2L3, h2L3, h2c⟩, h2⟩
      have hm4 : m = 4 := if_pos hb2C
      let e4 : Fin 4 ≃ Fin m := finCongr hm4.symm
      obtain ⟨G4, f4, hG4_nf, hG4_deg, hG4_L, hG4_p⟩ := k8_direct_r1_color w c0 hw_le4 hw_c0
        (fun j => dF (e4 j)) (e4.symm i_s) (fun j => need (e4 j))
        (fun j => by dsimp only [need]; by_cases h : j = e4.symm i_s; rw [if_pos h, if_pos (by rw [h]; simp)]; rw [if_neg h, if_neg (fun h' => h (by rw [← h']; simp))])
        (fun j => forbid8 (e4 j)) (fun j => af (e4 j))
        (fun e => L_list (e4 e.1, e.2))
        (fun j c h1 h2 h3 => hL_std (e4 j) c h1 h2 h3)
        (fun j c h1 h2 h3 => hL_af (e4 j) c h1 h2 h3)
        (fun j => S_0 (e4 j))
        (fun j => hS0_val.1 (e4 j))
        (fun j => hS0_val.2 (e4 j))
        c_star
        (by
          have heq : (Finset.univ.filter fun j : Fin 4 => c_star ∈ S_0 (e4 j)).card =
              (Finset.univ.filter fun i : Fin m => c_star ∈ S_0 i).card := by
            have himg : (Finset.univ.filter fun j : Fin 4 => c_star ∈ S_0 (e4 j)).image e4 =
                Finset.univ.filter fun i : Fin m => c_star ∈ S_0 i := by
              ext i; simp only [mem_image, mem_filter, mem_univ, true_and]
              exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ hj, fun hi => ⟨e4.symm i, by simpa using hi, by simp⟩⟩
            rw [← himg, card_image_of_injOn (fun a _ b _ h => e4.injective h)]
          rw [heq]; exact hcs_load7)
        (fun j hj => ⟨(hA_d2 (e4 j) hj).1, fun h => (hA_d2 (e4 j) hj).2 (by rw [h]; simp)⟩)
        (fun j hj => hA_af2 (e4 j) hj)
        (fun j hj => hA_af_nc (e4 j) hj)
        (fun hw5 j hj => hw5_hit hw5 (e4 j) hj)
      let G_fin : Finset (Fin m × Fin 8) := G4.image fun e => (e4 e.1, e.2)
      let f_fin : Fin m × Fin 8 → Fin 13 := fun e => f4 (e4.symm e.1, e.2)
      obtain ⟨MQF, h1, h2, h3, h4, h5, h6⟩ := k8_mqf_of_proper_edge_color L F Q W hFdjQ hW_subQ eW S EQQ EQF
        (fun e he => (mem_filter.mp he).2.2) col forbid8
        (fun i c hnf => by
          simp only [forbid8, mem_filter, mem_univ, true_and, not_or, not_exists] at hnf
          exact ⟨hnf.1, fun e' he' he'c hue' => hnf.2 e' ⟨he', hue', he'c⟩⟩)
        NQF (fun _ _ => filter_subset _ _) (fun _ _ f hf => (mem_filter.mp hf).2)
        need G_fin
        (fun e he => by obtain ⟨e', he', rfl⟩ := mem_image.mp he; exact hG4_nf e' he')
        (fun i => by
          have himg : (G4.filter fun e => e.1 = e4.symm i).image (fun e => (e4 e.1, e.2)) =
              G_fin.filter fun e => e.1 = i := by
            ext e; simp only [G_fin, mem_image, mem_filter]
            constructor
            · rintro ⟨e', ⟨he'G, he'1⟩, rfl⟩; exact ⟨⟨e', he'G, rfl⟩, by rw [he'1]; simp⟩
            · rintro ⟨⟨e', he'G, rfl⟩, he1⟩; exact ⟨e', ⟨he'G, by rw [← he1]; simp⟩, rfl⟩
          have hinj_e : Set.InjOn (fun e : Fin 4 × Fin 8 => (e4 e.1, e.2))
              ((G4.filter fun e => e.1 = e4.symm i) : Set _) :=
            fun _ _ _ _ h => Prod.ext (e4.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
          exact (congrArg Finset.card himg).symm.trans (by
            rw [card_image_of_injOn hinj_e, hG4_deg (e4.symm i)]; simp))
        f_fin
        (fun e he => by obtain ⟨e', he', rfl⟩ := mem_image.mp he; dsimp only [f_fin]; simpa [L_list] using hG4_L e' he')
        (fun e1 h1 e2 h2 hne hadj => by
          obtain ⟨a, ha, rfl⟩ := mem_image.mp h1; obtain ⟨b, hb, rfl⟩ := mem_image.mp h2
          dsimp only [f_fin]; simp only [Equiv.symm_apply_apply]
          exact hG4_p a ha b hb (fun h => hne (by rw [h])) (hadj.imp (fun h => e4.injective h) id))
      refine ⟨s, MQF, hsW, h1, h2, h3, h4, h5, fun u huW => ?_⟩
      have h6' := h6 (eW.symm ⟨u, huW⟩)
      simp only [Equiv.apply_symm_apply] at h6'
      rw [h6']; dsimp only [need, dF]
      have hiff : eW.symm ⟨u, huW⟩ = i_s ↔ u = s :=
        ⟨fun h => by have := congrArg (fun x => (eW x).1) h; simpa [his_val] using this, fun h => by subst h; rfl⟩
      simp [hiff]

set_option maxHeartbeats 3200000 in
/-- Stage 2.5 (`k = 8`): extend/retarget `MQF` from `k8_build_MQF` so every `v ∈ F_need`
is covered by at least one edge of `MQF`, while preserving `needQ u ≤ |MQF_u|` for all `u ∈ W`. -/
lemma k8_cover_Fneed (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (col : Block13 → Fin 8)
    (W : Block13)
    (hW_subQ : W ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3))
    (req : Fin 13 → ℕ)
    (MQF0 : Fin 8 → Finset Block13)
    (h0_sub : ∀ c, MQF0 c ⊆ L.filter fun e => e.card = 2 ∧
      ¬ e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3) ∧
      ¬ e ⊆ Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)
    (h0_match : ∀ c, ∀ e₁ ∈ MQF0 c, ∀ e₂ ∈ MQF0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (h0_disjS : ∀ c, ∀ e ∈ MQF0 c, Disjoint e ((L.filter fun b => 3 ≤ b.card).filter
      (fun b => ∃ hb : b ∈ L.filter fun b => 3 ≤ b.card, Fin.castSucc (c3 ⟨b, hb⟩) = c) |>.biUnion id))
    (h0_disjE : ∀ c, ∀ e ∈ MQF0 c, ∀ e' ∈ L.filter (fun e => e.card = 2 ∧
      e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)),
      col e' = c → Disjoint e e')
    (h0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (MQF0 c₁) (MQF0 c₂))
    (h0_req : ∀ u ∈ W, req u ≤ (((L.filter fun e => e.card = 2 ∧
      ¬ e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3) ∧
      ¬ e ⊆ Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).filter
      fun e => u ∈ e) ∩ Finset.univ.biUnion MQF0).card)
    (hI_bound :
      let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
      let Q := Finset.univ \ F
      let L3 := L.filter fun b => 3 ≤ b.card
      let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
      let c8 : ↑L3 → Fin 8 := fun A => Fin.castSucc (c3 A)
      let S (c : Fin 8) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c8 ⟨b, hb⟩ = c).biUnion id
      let F_need := F.filter fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 6
      let Fcols (v : Fin 13) : Finset (Fin 8) :=
        (C.filter fun B => v ∈ B).attach.image fun B => c8 ⟨B.1, hCL (mem_filter.mp B.2).1⟩
      let Qcov (c : Fin 8) : Block13 := Q.filter fun u => u ∈ S c ∨ ∃ e ∈ EQQ, col e = c ∧ u ∈ e
      ∀ v ∈ F_need, (∑ c : Fin 8, (Qcov c).card) + F_need.card ≤ 30 + ∑ c ∈ Fcols v, (Qcov c).card) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    let Q := Finset.univ \ F
    let L3 := L.filter fun b => 3 ≤ b.card
    let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
    let EQF := L.filter fun e => e.card = 2 ∧ ¬ e ⊆ Q ∧ ¬ e ⊆ F
    let c8 : ↑L3 → Fin 8 := fun A => Fin.castSucc (c3 A)
    let S (c : Fin 8) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c8 ⟨b, hb⟩ = c).biUnion id
    let F_need := F.filter fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 6
    ∃ MQF : Fin 8 → Finset Block13,
      (∀ c, MQF c ⊆ EQF) ∧
      (∀ c, ∀ e₁ ∈ MQF c, ∀ e₂ ∈ MQF c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ MQF c, Disjoint e (S c)) ∧
      (∀ c, ∀ e ∈ MQF c, ∀ e' ∈ EQQ, col e' = c → Disjoint e e') ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (MQF c₁) (MQF c₂)) ∧
      (∀ u ∈ W, req u ≤ ((EQF.filter fun e => u ∈ e) ∩ Finset.univ.biUnion MQF).card) ∧
      (∀ v ∈ F_need, ∃ c : Fin 8, ∃ e ∈ MQF c, v ∈ e) := by
  intro F Q L3 EQQ EQF c8 S F_need
  have hQ6 : Q.card = 6 := by rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  have hno_in_F := (fano_pair_covered_by_C L hlin C hCL hF7 hBF3).2
  let Fcols (v : Fin 13) : Finset (Fin 8) :=
    (C.filter fun B => v ∈ B).attach.image fun B => c8 ⟨B.1, hCL (mem_filter.mp B.2).1⟩
  let Qcov (c : Fin 8) : Block13 := Q.filter fun u => u ∈ S c ∨ ∃ e ∈ EQQ, col e = c ∧ u ∈ e
  -- Properties of every v ∈ F_need: all 6 edges {u, v} are in EQF, v ∉ D for all D ∈ Ext, |Fcols v| = 3!
  have hFn_edges : ∀ v ∈ F_need, ∀ u ∈ Q, ({u, v} : Block13) ∈ EQF := fun v hv => by
    have hvF := (mem_filter.mp hv).1
    have h6 := (mem_filter.mp hv).2
    let Qv : Block13 := Q.filter fun u => ({u, v} : Block13) ∈ EQF
    have himg : Qv.image (fun u => ({u, v} : Block13)) = L.filter fun e => e.card = 2 ∧ v ∈ e := by
      ext e; simp only [Qv, EQF, mem_image, mem_filter]
      constructor
      · rintro ⟨u, ⟨_, ⟨heL, he2, _, _⟩⟩, rfl⟩; exact ⟨heL, he2, mem_insert_of_mem (mem_singleton_self _)⟩
      · rintro ⟨heL, he2, hve⟩
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
        have hnotF := hno_in_F {a, b} heL (card_pair hab)
        rcases (by simpa using hve : v = a ∨ v = b) with rfl | rfl
        · have hbQ : b ∈ Q := mem_sdiff.mpr ⟨mem_univ b, fun hbF => hnotF fun z hz => by
            rcases (by simpa using hz : z = v ∨ z = b) with rfl | rfl <;> assumption⟩
          refine ⟨b, ⟨hbQ, ⟨by rwa [pair_comm], by rw [card_pair hab.symm],
            fun hq => (mem_sdiff.mp (hq (mem_insert_of_mem (mem_singleton_self _)))).2 hvF,
            by rwa [pair_comm]⟩⟩, pair_comm b v⟩
        · have haQ : a ∈ Q := mem_sdiff.mpr ⟨mem_univ a, fun haF => hnotF fun z hz => by
            rcases (by simpa using hz : z = a ∨ z = v) with rfl | rfl <;> assumption⟩
          exact ⟨a, ⟨haQ, ⟨heL, card_pair hab,
            fun hq => (mem_sdiff.mp (hq (mem_insert_of_mem (mem_singleton_self _)))).2 hvF, hnotF⟩⟩, rfl⟩
    have hQv_eq : Qv = Q := eq_of_subset_of_card_le (filter_subset _ _) (by
      have h1 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ Qv.card := by rw [← himg]; exact card_image_le
      omega)
    intro u huQ
    have huQv : u ∈ Qv := hQv_eq.symm ▸ huQ
    exact (mem_filter.mp huQv).2
  have hFn_S : ∀ v ∈ F_need, ∀ c : Fin 8, c ∉ Fcols v → v ∉ S c := fun v hv c hnc hvS => by
    obtain ⟨B, hBF, hvB⟩ := mem_biUnion.mp hvS
    obtain ⟨hBL3, _, hBc⟩ := mem_filter.mp hBF
    by_cases hBC : B ∈ C
    · apply hnc; exact mem_image.mpr ⟨⟨B, mem_filter.mpr ⟨hBC, hvB⟩⟩, mem_attach _ _, hBc⟩
    · -- B ∈ Ext and v ∈ B: |B ∩ Q| ≥ 2 so ∃ u ∈ B ∩ Q, then {u, v} ⊆ B ∩ {u, v} violates hlin!
      have hB3 := (mem_filter.mp hBL3).2
      have hBF1' : (B ∩ F).card ≤ 1 := hDF1 B hBL3 hBC
      have hdj : Disjoint (B ∩ Q) (B ∩ F) := disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hun : (B ∩ Q) ∪ (B ∩ F) = B := by
        ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        by_cases hx : x ∈ F <;> simp [hx]
      obtain ⟨u, hu⟩ := card_pos.mp (by have := card_union_of_disjoint hdj; rw [hun] at this; omega : 0 < (B ∩ Q).card)
      have huB := (mem_inter.mp hu).1; have huQ := (mem_inter.mp hu).2
      have huv_eqf := hFn_edges v hv u huQ
      have huvL := (mem_filter.mp huv_eqf).1
      have huv_ne : u ≠ v := fun h => (mem_sdiff.mp huQ).2 (h ▸ (mem_filter.mp hv).1)
      have hB_ne : B ≠ {u, v} := fun h => by rw [h, card_pair huv_ne] at hB3; omega
      have hsub : ({u, v} : Block13) ⊆ B ∩ {u, v} :=
        subset_inter (insert_subset huB (singleton_subset_iff.mpr hvB)) Subset.rfl
      have hle := (card_le_card hsub).trans (hlin B (mem_filter.mp hBL3).1 {u, v} huvL hB_ne)
      rw [card_pair huv_ne] at hle; omega
  have hFcols3 : ∀ v ∈ F_need, (Fcols v).card = 3 := fun v hv => by
    have hvF := (mem_filter.mp hv).1
    have hinj : Set.InjOn (fun B : ↑(C.filter fun B => v ∈ B) => c8 ⟨B.1, hCL (mem_filter.mp B.2).1⟩)
        ((C.filter fun B => v ∈ B).attach : Set _) := fun A _ B _ heq => by
      by_contra hne
      exact hc3_prop _ _ (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
        ⟨v, mem_inter.mpr ⟨(mem_filter.mp A.2).2, (mem_filter.mp B.2).2⟩⟩ (Fin.castSucc_injective 7 heq)
    dsimp only [Fcols]
    rw [card_image_of_injOn hinj, card_attach, (mem_filter.mp hvF).2]
  -- Maximize |Cov(MQF)| over valid MQF!
  let Valid (M : Fin 8 → Finset Block13) : Prop :=
    (∀ c, M c ⊆ EQF) ∧
    (∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ c, ∀ e ∈ M c, Disjoint e (S c)) ∧
    (∀ c, ∀ e ∈ M c, ∀ e' ∈ EQQ, col e' = c → Disjoint e e') ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
    (∀ u ∈ W, req u ≤ ((EQF.filter fun e => u ∈ e) ∩ Finset.univ.biUnion M).card)
  let Cov (M : Fin 8 → Finset Block13) : Block13 :=
    F_need.filter fun v => ∃ c : Fin 8, ∃ e ∈ M c, v ∈ e
  let P (d : ℕ) : Prop := ∃ M, Valid M ∧ F_need.card - (Cov M).card = d
  have hexP : ∃ d, P d := ⟨F_need.card - (Cov MQF0).card, MQF0,
    ⟨h0_sub, h0_match, h0_disjS, h0_disjE, h0_pdisj, h0_req⟩, rfl⟩
  obtain ⟨MQF, hval, hmin_eq⟩ := Nat.find_spec hexP
  have hmin : ∀ M', Valid M' → F_need.card - (Cov MQF).card ≤ F_need.card - (Cov M').card := fun M' hM' =>
    hmin_eq.symm ▸ Nat.find_min' hexP ⟨M', hM', rfl⟩
  refine ⟨MQF, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1, hval.2.2.2.2.2, ?_⟩
  by_contra hnotall; push Not at hnotall
  obtain ⟨v0, hv0Fn, hv0_uncov⟩ := hnotall
  have hv0F : v0 ∈ F := (mem_filter.mp hv0Fn).1
  have hv0_nCov : v0 ∉ Cov MQF := fun h => by
    obtain ⟨c, e, he, hv⟩ := (mem_filter.mp h).2; exact hv0_uncov c e he hv
  have hCov_lt : (Cov MQF).card < F_need.card := by
    have hsub : Cov MQF ⊆ F_need.erase v0 := fun v hv =>
      mem_erase.mpr ⟨fun h => hv0_nCov (h ▸ hv), (mem_filter.mp hv).1⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem hv0Fn] at hle
    have := card_pos.mpr ⟨v0, hv0Fn⟩; omega
  -- Consider all 30 pairs (u, c) ∈ Q × (univ \ Fcols v0)!
  let C_av : Finset (Fin 8) := Finset.univ \ Fcols v0
  have hCav5 : C_av.card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hFcols3 v0 hv0Fn]
  let Pairs : Finset (Fin 13 × Fin 8) := Q ×ˢ C_av
  have hPairs30 : Pairs.card = 30 := by rw [card_product, hQ6, hCav5]
  -- Bad1 = {(u, c) ∈ Pairs | u ∈ Qcov c}, Bad2 = {(u, c) ∈ Pairs | u ∉ Qcov c ∧ ∃ f ∈ Cov MQF, {u, f} ∈ MQF c ∧ unique edge of MQF covering f}!
  let Bad1 : Finset (Fin 13 × Fin 8) := Pairs.filter fun p => p.1 ∈ Qcov p.2
  let Bad2 : Finset (Fin 13 × Fin 8) := Pairs.filter fun p =>
    ∃ f ∈ Cov MQF, ({p.1, f} : Block13) ∈ MQF p.2 ∧
      ∀ c' : Fin 8, ∀ e' ∈ MQF c', f ∈ e' → c' = p.2 ∧ e' = {p.1, f}
  have hBad1_eq : Bad1.card = ∑ c ∈ C_av, (Qcov c).card := by
    have heq : Bad1 = C_av.biUnion fun c => (Qcov c).image fun u => (u, c) := by
      ext ⟨u, c⟩; simp only [Bad1, Pairs, mem_filter, mem_product, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨_, hcC⟩, huQ⟩; exact ⟨c, hcC, u, huQ, rfl⟩
      · rintro ⟨c', hc'C, u', hu'Q, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨(mem_filter.mp hu'Q).1, hc'C⟩, hu'Q⟩
    have hpw : (C_av : Set (Fin 8)).PairwiseDisjoint fun c => (Qcov c).image fun u => (u, c) := fun a _ b _ hab =>
      disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h⟩ := mem_image.mp h2
        exact hab (congrArg Prod.snd h).symm
    rw [heq, card_biUnion hpw]
    exact sum_congr rfl fun c _ => card_image_of_injOn fun _ _ _ _ h => congrArg Prod.fst h
  have hBad1_sum : Bad1.card + ∑ c ∈ Fcols v0, (Qcov c).card = ∑ c : Fin 8, (Qcov c).card := by
    rw [hBad1_eq, ← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (subset_univ _)]
  have hBad2_le : Bad2.card ≤ (Cov MQF).card := by
    have hex_f : ∀ p ∈ Bad2, ∃ f ∈ Cov MQF, ({p.1, f} : Block13) ∈ MQF p.2 ∧
        ∀ c' : Fin 8, ∀ e' ∈ MQF c', f ∈ e' → c' = p.2 ∧ e' = {p.1, f} := fun p hp => (mem_filter.mp hp).2
    choose fn hfn_cov hfn_M hfn_uniq using hex_f
    have hinj : Set.InjOn (fun p : ↑Bad2 => fn p.1 p.2) (Bad2.attach : Set _) := fun p1 _ p2 _ heq => by
      have h1 := hfn_uniq p1.1 p1.2 p2.1.2 {p2.1.1, fn p2.1 p2.2} (hfn_M p2.1 p2.2)
        (by dsimp only at heq; rw [heq]; exact mem_insert_of_mem (mem_singleton_self _))
      have hc_eq : p2.1.2 = p1.1.2 := h1.1
      have he_eq : ({p2.1.1, fn p2.1 p2.2} : Block13) = {p1.1.1, fn p1.1 p1.2} := h1.2
      have hu2Q : p2.1.1 ∈ Q := (mem_product.mp (mem_filter.mp p2.2).1).1
      have hf1F : fn p1.1 p1.2 ∈ F := (mem_filter.mp (mem_filter.mp (hfn_cov p1.1 p1.2)).1).1
      have hu_mem : p2.1.1 ∈ ({p1.1.1, fn p1.1 p1.2} : Block13) := he_eq ▸ mem_insert_self _ _
      have hu_eq : p2.1.1 = p1.1.1 := by
        rcases (by simpa using hu_mem : p2.1.1 = p1.1.1 ∨ p2.1.1 = fn p1.1 p1.2) with h | h
        · exact h
        · exact absurd (h ▸ hf1F) (mem_sdiff.mp hu2Q).2
      exact Subtype.ext (Prod.ext hu_eq.symm hc_eq.symm)
    have himg : (Bad2.attach.image fun p => fn p.1 p.2) ⊆ Cov MQF :=
      image_subset_iff.mpr fun p _ => hfn_cov p.1 p.2
    calc Bad2.card = Bad2.attach.card := card_attach.symm
      _ = (Bad2.attach.image fun p => fn p.1 p.2).card := (card_image_of_injOn hinj).symm
      _ ≤ (Cov MQF).card := card_le_card himg
  have hlt30 : (Bad1 ∪ Bad2).card < Pairs.card := by
    have h1 := card_union_le Bad1 Bad2
    have h2 : (∑ c : Fin 8, (Qcov c).card) + F_need.card ≤ 30 + ∑ c ∈ Fcols v0, (Qcov c).card := hI_bound v0 hv0Fn
    omega
  obtain ⟨⟨u, c⟩, hucP, huc_nbad⟩ : ∃ p ∈ Pairs, p ∉ Bad1 ∪ Bad2 := by
    by_contra hall; push Not at hall
    have := card_le_card hall; omega
  have huQ : u ∈ Q := (mem_product.mp hucP).1
  have hcCav : c ∈ C_av := (mem_product.mp hucP).2
  have hc_nF : c ∉ Fcols v0 := (mem_sdiff.mp hcCav).2
  have hu_nQcov : u ∉ Qcov c := fun h => huc_nbad (mem_union_left _ (mem_filter.mpr ⟨hucP, h⟩))
  have huc_nBad2 : ¬ ∃ f ∈ Cov MQF, ({u, f} : Block13) ∈ MQF c ∧
      ∀ c' : Fin 8, ∀ e' ∈ MQF c', f ∈ e' → c' = c ∧ e' = {u, f} :=
    fun h => huc_nbad (mem_union_right _ (mem_filter.mpr ⟨hucP, h⟩))
  have huv0_EQF : ({u, v0} : Block13) ∈ EQF := hFn_edges v0 hv0Fn u huQ
  have huv0_disjS : Disjoint ({u, v0} : Block13) (S c) := disjoint_left.mpr fun x hx hxS => by
    rcases (by simpa using hx : x = u ∨ x = v0) with hxu | hxv
    · exact hu_nQcov (mem_filter.mpr ⟨huQ, Or.inl (hxu ▸ hxS)⟩)
    · exact hFn_S v0 hv0Fn c hc_nF (hxv ▸ hxS)
  have huv0_disjE : ∀ e' ∈ EQQ, col e' = c → Disjoint ({u, v0} : Block13) e' := fun e' he' hce' =>
    disjoint_left.mpr fun x hx hxe' => by
      rcases (by simpa using hx : x = u ∨ x = v0) with hxu | hxv
      · exact hu_nQcov (mem_filter.mpr ⟨huQ, Or.inr ⟨e', he', hce', hxu ▸ hxe'⟩⟩)
      · exact (mem_sdiff.mp ((mem_filter.mp he').2.2 (hxv ▸ hxe'))).2 hv0F
  have huv0_notM : ∀ c' : Fin 8, ({u, v0} : Block13) ∉ MQF c' := fun c' h =>
    hv0_uncov c' {u, v0} h (mem_insert_of_mem (mem_singleton_self _))
  -- Case 1: u is in NO edge of MQF c -> ADD {u, v0} to MQF c!
  by_cases hu_hit : ∃ e ∈ MQF c, u ∈ e
  · -- Case 2: u is in a unique edge e0 ∈ MQF c -> REPLACE e0 by {u, v0} in MQF c!
    obtain ⟨e0, he0M, hue0⟩ := hu_hit
    have he0_EQF := hval.1 c he0M
    have he0_2 := (mem_filter.mp he0_EQF).2.1
    obtain ⟨a, b, hab, he0_eq⟩ := card_eq_two.mp he0_2
    have hex_f0 : ∃ f0 ∈ F, e0 = {u, f0} := by
      rcases (by simpa [he0_eq] using hue0 : u = a ∨ u = b) with hua | hub
      · have hbF : b ∈ F := by
          by_contra h; apply (mem_filter.mp he0_EQF).2.2.1; intro z hz
          rcases (by simpa [he0_eq, ← hua] using hz : z = u ∨ z = b) with hzu | hzb
          · exact hzu.symm ▸ huQ
          · exact hzb.symm ▸ mem_sdiff.mpr ⟨mem_univ b, h⟩
        exact ⟨b, hbF, hua ▸ he0_eq⟩
      · have haF : a ∈ F := by
          by_contra h; apply (mem_filter.mp he0_EQF).2.2.1; intro z hz
          rcases (by simpa [he0_eq, ← hub] using hz : z = a ∨ z = u) with hza | hzu
          · exact hza.symm ▸ mem_sdiff.mpr ⟨mem_univ a, h⟩
          · exact hzu.symm ▸ huQ
        exact ⟨a, haF, (hub ▸ he0_eq).trans (pair_comm a u)⟩
    obtain ⟨f0, hf0F, he0_uf⟩ := hex_f0
    let M' : Fin 8 → Finset Block13 := fun c' => if c' = c then insert {u, v0} ((MQF c).erase e0) else MQF c'
    have hM'_val : Valid M' := by
      refine ⟨fun c' => ?_, fun c' e1 h1 e2 h2 hne => ?_, fun c' e he => ?_,
        fun c' e he e' he' hce' => ?_, fun c1 c2 hc12 => ?_, fun w hwW => ?_⟩
      · dsimp only [M']; split_ifs with h
        · exact insert_subset huv0_EQF ((erase_subset _ _).trans (hval.1 c))
        · exact hval.1 c'
      · dsimp only [M'] at h1 h2; split_ifs at h1 h2 with h
        · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · refine disjoint_left.mpr fun x hx1 hx2 => ?_
            rcases (by simpa using hx1 : x = u ∨ x = v0) with hxu | hxv
            · exact disjoint_left.mp (hval.2.1 c e0 he0M e2 (mem_of_mem_erase h2') (mem_erase.mp h2').1.symm) hue0 (hxu ▸ hx2)
            · exact hv0_uncov c e2 (mem_of_mem_erase h2') (hxv ▸ hx2)
          · refine disjoint_right.mpr fun x hx2 hx1 => ?_
            rcases (by simpa using hx2 : x = u ∨ x = v0) with hxu | hxv
            · exact disjoint_left.mp (hval.2.1 c e0 he0M e1 (mem_of_mem_erase h1') (mem_erase.mp h1').1.symm) hue0 (hxu ▸ hx1)
            · exact hv0_uncov c e1 (mem_of_mem_erase h1') (hxv ▸ hx1)
          · exact hval.2.1 c e1 (mem_of_mem_erase h1') e2 (mem_of_mem_erase h2') hne
        · exact hval.2.1 c' e1 h1 e2 h2 hne
      · dsimp only [M'] at he; split_ifs at he with h
        · rw [h]; rcases mem_insert.mp he with rfl | he'
          · exact huv0_disjS
          · exact hval.2.2.1 c e (mem_of_mem_erase he')
        · exact hval.2.2.1 c' e he
      · dsimp only [M'] at he; split_ifs at he with h
        · rw [h] at hce'; rcases mem_insert.mp he with rfl | heM
          · exact huv0_disjE e' he' hce'
          · exact hval.2.2.2.1 c e (mem_of_mem_erase heM) e' he' hce'
        · exact hval.2.2.2.1 c' e he e' he' hce'
      · dsimp only [M']; split_ifs with h1 h2 h2
        · exact absurd (h1.trans h2.symm) hc12
        · rw [h1] at hc12; exact disjoint_insert_left.mpr ⟨huv0_notM c2, (hval.2.2.2.2.1 c c2 hc12).mono_left (erase_subset _ _)⟩
        · rw [h2] at hc12; exact disjoint_insert_right.mpr ⟨huv0_notM c1, (hval.2.2.2.2.1 c1 c hc12).mono_right (erase_subset _ _)⟩
        · exact hval.2.2.2.2.1 c1 c2 hc12
      · -- Coverage of every w ∈ W is unchanged (for w ≠ u, e0 didn't contain w; for w = u, replaced e0 by {u, v0})!
        have hbi_eq : Finset.univ.biUnion M' = insert {u, v0} ((Finset.univ.biUnion MQF).erase e0) := by
          ext e; simp only [M', mem_biUnion, mem_univ, true_and, mem_insert, mem_erase]
          constructor
          · rintro ⟨c', hc'⟩; by_cases h : c' = c
            · rw [if_pos h] at hc'
              rcases mem_insert.mp hc' with rfl | h'
              · exact Or.inl rfl
              · exact Or.inr ⟨(mem_erase.mp h').1, c, mem_of_mem_erase h'⟩
            · rw [if_neg h] at hc'
              exact Or.inr ⟨fun heq => disjoint_left.mp (hval.2.2.2.2.1 c' c h) hc' (heq ▸ he0M), c', hc'⟩
          · rintro (rfl | ⟨hne, c', hc'⟩)
            · exact ⟨c, by simp⟩
            · by_cases h : c' = c
              · exact ⟨c, by simp [h ▸ hc', hne]⟩
              · exact ⟨c', by simp [h, hc']⟩
        have he0_nW : ∀ w ∈ W, w ≠ u → w ∉ e0 := fun w hwW hwu hwe0 => by
          rw [he0_uf] at hwe0
          rcases (by simpa using hwe0 : w = u ∨ w = f0) with h | h
          · exact hwu h
          · exact (mem_sdiff.mp (hW_subQ hwW)).2 (h ▸ hf0F)
        rw [hbi_eq]
        by_cases hwu : w = u
        · subst hwu
          have heq_int : (EQF.filter fun e => w ∈ e) ∩ insert {w, v0} ((Finset.univ.biUnion MQF).erase e0) =
              insert {w, v0} (((EQF.filter fun e => w ∈ e) ∩ Finset.univ.biUnion MQF).erase e0) := by
            ext e; simp only [mem_inter, mem_insert, mem_erase, mem_filter]
            constructor
            · rintro ⟨h1, rfl | ⟨hne, h2⟩⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hne, h1, h2⟩
            · rintro (rfl | ⟨hne, h1, h2⟩)
              · exact ⟨⟨huv0_EQF, mem_insert_self _ _⟩, Or.inl rfl⟩
              · exact ⟨h1, Or.inr ⟨hne, h2⟩⟩
          rw [heq_int, card_insert_of_notMem (fun h => by
            obtain ⟨c', _, hc'⟩ := mem_biUnion.mp (mem_inter.mp (mem_of_mem_erase h)).2
            exact huv0_notM c' hc'), card_erase_of_mem (mem_inter.mpr ⟨mem_filter.mpr ⟨he0_EQF, hue0⟩,
              mem_biUnion.mpr ⟨c, mem_univ _, he0M⟩⟩)]
          have hpos : 1 ≤ ((EQF.filter fun e => w ∈ e) ∩ Finset.univ.biUnion MQF).card :=
            card_pos.mpr ⟨e0, mem_inter.mpr ⟨mem_filter.mpr ⟨he0_EQF, hue0⟩, mem_biUnion.mpr ⟨c, mem_univ _, he0M⟩⟩⟩
          have := hval.2.2.2.2.2 w hwW; omega
        · have hsub : (EQF.filter fun e => w ∈ e) ∩ Finset.univ.biUnion MQF ⊆
              (EQF.filter fun e => w ∈ e) ∩ insert {u, v0} ((Finset.univ.biUnion MQF).erase e0) := fun e he => by
            obtain ⟨h1, h2⟩ := mem_inter.mp he
            have hne : e ≠ e0 := fun h => he0_nW w hwW hwu (h ▸ (mem_filter.mp h1).2)
            exact mem_inter.mpr ⟨h1, mem_insert_of_mem (mem_erase.mpr ⟨hne, h2⟩)⟩
          exact (hval.2.2.2.2.2 w hwW).trans (card_le_card hsub)
    -- Show insert v0 (Cov MQF) ⊆ Cov M'!
    have hCov_inc : insert v0 (Cov MQF) ⊆ Cov M' := fun v hv => by
      rcases mem_insert.mp hv with hvv0 | hvC
      · exact mem_filter.mpr ⟨hvv0 ▸ hv0Fn, c, {u, v0}, by dsimp only [M']; rw [if_pos rfl]; exact mem_insert_self _ _,
          hvv0.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
      · have hvFn := (mem_filter.mp hvC).1
        by_cases hvf : v = f0
        · subst hvf
          -- Since (u, c) ∉ Bad2 and v ∈ Cov MQF and e0 = {u, v} ∈ MQF c, ∃ another (c', e') ≠ (c, e0) covering v!
          have hex_oth : ∃ c' : Fin 8, ∃ e' ∈ MQF c', v ∈ e' ∧ ¬ (c' = c ∧ e' = {u, v}) := by
            by_contra hall; push Not at hall
            exact huc_nBad2 ⟨v, hvC, he0_uf ▸ he0M, hall⟩
          obtain ⟨c', e', he'M, hve', hne'⟩ := hex_oth
          refine mem_filter.mpr ⟨hvFn, c', e', ?_, hve'⟩
          dsimp only [M']; split_ifs with hc'
          · subst hc'; exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hne' ⟨rfl, h.trans he0_uf⟩, he'M⟩)
          · exact he'M
        · obtain ⟨c', e', he'M, hve'⟩ := (mem_filter.mp hvC).2
          have hne0 : e' ≠ e0 := fun h => by
            rw [h, he0_uf] at hve'
            rcases (by simpa using hve' : v = u ∨ v = f0) with hvu | hvf'
            · exact (mem_sdiff.mp huQ).2 (hvu ▸ (mem_filter.mp hvFn).1)
            · exact hvf hvf'
          refine mem_filter.mpr ⟨hvFn, c', e', ?_, hve'⟩
          dsimp only [M']; split_ifs with hc'
          · subst hc'; exact mem_insert_of_mem (mem_erase.mpr ⟨hne0, he'M⟩)
          · exact he'M
    have hcard_gt : (Cov MQF).card < (Cov M').card := by
      have h1 := card_le_card hCov_inc
      rw [card_insert_of_notMem hv0_nCov] at h1; omega
    have hle_Fn : (Cov M').card ≤ F_need.card := card_le_card (filter_subset _ _)
    have hmin' := hmin M' hM'_val; omega
  · -- Case 1: u is in NO edge of MQF c -> ADD {u, v0} to MQF c!
    push Not at hu_hit
    let M' : Fin 8 → Finset Block13 := fun c' => if c' = c then insert {u, v0} (MQF c) else MQF c'
    have hM'_val : Valid M' := by
      refine ⟨fun c' => ?_, fun c' e1 h1 e2 h2 hne => ?_, fun c' e he => ?_,
        fun c' e he e' he' hce' => ?_, fun c1 c2 hc12 => ?_, fun w hwW => ?_⟩
      · dsimp only [M']; split_ifs with h
        · exact insert_subset huv0_EQF (hval.1 c)
        · exact hval.1 c'
      · dsimp only [M'] at h1 h2; split_ifs at h1 h2 with h
        · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · refine disjoint_left.mpr fun x hx1 hx2 => ?_
            rcases (by simpa using hx1 : x = u ∨ x = v0) with hxu | hxv
            · exact hu_hit e2 h2' (hxu ▸ hx2)
            · exact hv0_uncov c e2 h2' (hxv ▸ hx2)
          · refine disjoint_right.mpr fun x hx2 hx1 => ?_
            rcases (by simpa using hx2 : x = u ∨ x = v0) with hxu | hxv
            · exact hu_hit e1 h1' (hxu ▸ hx1)
            · exact hv0_uncov c e1 h1' (hxv ▸ hx1)
          · exact hval.2.1 c e1 h1' e2 h2' hne
        · exact hval.2.1 c' e1 h1 e2 h2 hne
      · dsimp only [M'] at he; split_ifs at he with h
        · rw [h]; rcases mem_insert.mp he with rfl | he'
          · exact huv0_disjS
          · exact hval.2.2.1 c e he'
        · exact hval.2.2.1 c' e he
      · dsimp only [M'] at he; split_ifs at he with h
        · rw [h] at hce'; rcases mem_insert.mp he with rfl | heM
          · exact huv0_disjE e' he' hce'
          · exact hval.2.2.2.1 c e heM e' he' hce'
        · exact hval.2.2.2.1 c' e he e' he' hce'
      · dsimp only [M']; split_ifs with h1 h2 h2
        · exact absurd (h1.trans h2.symm) hc12
        · rw [h1] at hc12; exact disjoint_insert_left.mpr ⟨huv0_notM c2, hval.2.2.2.2.1 c c2 hc12⟩
        · rw [h2] at hc12; exact disjoint_insert_right.mpr ⟨huv0_notM c1, hval.2.2.2.2.1 c1 c hc12⟩
        · exact hval.2.2.2.2.1 c1 c2 hc12
      · have hsub : Finset.univ.biUnion MQF ⊆ Finset.univ.biUnion M' := fun e he => by
          obtain ⟨c', _, hc'⟩ := mem_biUnion.mp he
          refine mem_biUnion.mpr ⟨c', mem_univ _, ?_⟩
          dsimp only [M']; split_ifs with h
          · exact mem_insert_of_mem (h ▸ hc')
          · exact hc'
        exact (hval.2.2.2.2.2 w hwW).trans (card_le_card (inter_subset_inter Subset.rfl hsub))
    have hCov_inc : insert v0 (Cov MQF) ⊆ Cov M' := fun v hv => by
      rcases mem_insert.mp hv with hvv0 | hvC
      · exact mem_filter.mpr ⟨hvv0 ▸ hv0Fn, c, {u, v0}, by dsimp only [M']; rw [if_pos rfl]; exact mem_insert_self _ _,
          hvv0.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
      · obtain ⟨c', e', he'M, hve'⟩ := (mem_filter.mp hvC).2
        refine mem_filter.mpr ⟨(mem_filter.mp hvC).1, c', e', ?_, hve'⟩
        dsimp only [M']; split_ifs with h
        · subst h; exact mem_insert_of_mem he'M
        · exact he'M
    have hcard_gt : (Cov MQF).card < (Cov M').card := by
      have h1 := card_le_card hCov_inc
      rw [card_insert_of_notMem hv0_nCov] at h1; omega
    have hle_Fn : (Cov M').card ≤ F_need.card := card_le_card (filter_subset _ _)
    have hmin' := hmin M' hM'_val; omega

set_option maxHeartbeats 4000000 in
/-- Master `k = 8` Stage 2 + full closer for BOTH `k_4 = 1` (`b₂ ∉ C`) and `k_4 = 2` (`b₂ ∈ C`),
covering both Hall-pass and Hall-fail colorings of `L_3`, given any Stage 1 coloring `col0` of `EQQ`. -/
lemma close_fano_stage2_k8 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card) (hC7 : C.card = 7)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (hb1C : b₁ ∈ C)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hstruct :
      (∀ c : Fin 7, (((L.filter fun b => 3 ≤ b.card) \ C).filter fun D =>
          ∃ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 = D ∧ c3 A = c).card ≤ 1) ∨
      (b₂ ∈ C ∧ ∃ c0 : Fin 7,
        (((L.filter fun b => 3 ≤ b.card) \ C).filter fun D =>
          ∃ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 = D ∧ c3 A = c0).card = 2 ∧
        ∀ c : Fin 7, c ≠ c0 → (((L.filter fun b => 3 ≤ b.card) \ C).filter fun D =>
          ∃ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 = D ∧ c3 A = c).card ≤ 1))
    (col0 : Block13 → Fin 8)
    (hcol0_disj : ∀ e ∈ L.filter fun e => e.card = 2 ∧
        e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
      Disjoint e (((L.filter fun b => 3 ≤ b.card).filter fun b =>
        ∃ hb : b ∈ L.filter fun b => 3 ≤ b.card, Fin.castSucc (c3 ⟨b, hb⟩) = col0 e).biUnion id))
    (hcol0_prop : ∀ e₁ ∈ L.filter fun e => e.card = 2 ∧
        e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
      ∀ e₂ ∈ L.filter fun e => e.card = 2 ∧
        e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
      e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col0 e₁ ≠ col0 e₂) :
    False := by
  let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
  let Q := Finset.univ \ F
  let L3 := L.filter fun b => 3 ≤ b.card
  let Ext := L3 \ C
  let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
  let EQF := L.filter fun e => e.card = 2 ∧ ¬ e ⊆ Q ∧ ¬ e ⊆ F
  let c8 : ↑L3 → Fin 8 := fun A => Fin.castSucc (c3 A)
  let S (c : Fin 8) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c8 ⟨b, hb⟩ = c).biUnion id
  let W : Block13 := if b₂ ∈ C then Q \ (b₁ ∪ b₂) else Q \ b₁
  let dExtF (u : Fin 13) : ℕ := (Ext.filter fun b => u ∈ b ∧ ¬ b ⊆ Q).card
  let F_need : Block13 := F.filter fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 6
  let Fcols (v : Fin 13) : Finset (Fin 8) :=
    (C.filter fun B => v ∈ B).attach.image fun B => c8 ⟨B.1, hCL (mem_filter.mp B.2).1⟩
  let Qcov (col : Block13 → Fin 8) (c : Fin 8) : Block13 :=
    Q.filter fun u => u ∈ S c ∨ ∃ e ∈ EQQ, col e = c ∧ u ∈ e
  have hQ6 : Q.card = 6 := by rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  have hCL_L : C ⊆ L := hCL.trans (filter_subset _ _)
  have hExt_le6 : Ext.card ≤ 6 := by rw [card_sdiff_of_subset hCL, hC7]; omega
  have hW_subQ : W ⊆ Q := by dsimp only [W]; split_ifs <;> exact sdiff_subset
  have hno_in_F := (fano_pair_covered_by_C L hlin C hCL hF7 hBF3).2
  -- Every v ∈ F has d2(v) ≤ 6, and every v ∈ F_need has all 6 edges {u, v} ∈ EQF and all C-blocks through v ⊆ F!
  have hd2F_le6 : ∀ v ∈ F, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 6 := fun v hvF => by
    have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ Q.image fun u => ({v, u} : Block13) := fun e he => by
      obtain ⟨heL, he2, hve⟩ := mem_filter.mp he
      obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp he2
      have hnotF := hno_in_F e heL he2
      rcases (by simpa [heab] using hve : v = a ∨ v = b) with rfl | rfl
      · have hbQ : b ∈ Q := mem_sdiff.mpr ⟨mem_univ b, fun hbF => hnotF fun z hz => by
          rcases (by simpa [heab] using hz : z = v ∨ z = b) with rfl | rfl <;> assumption⟩
        exact mem_image.mpr ⟨b, hbQ, heab.symm⟩
      · have haQ : a ∈ Q := mem_sdiff.mpr ⟨mem_univ a, fun haF => hnotF fun z hz => by
          rcases (by simpa [heab] using hz : z = a ∨ z = v) with rfl | rfl <;> assumption⟩
        exact mem_image.mpr ⟨a, haQ, (heab.trans (pair_comm a v)).symm⟩
    exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq hQ6))
  have hFn_C_subF : ∀ v ∈ F_need, ∀ B ∈ C, v ∈ B → B ⊆ F := fun v hv B hBC hvB => by
    intro u huB
    by_contra huF
    have huQ : u ∈ Q := mem_sdiff.mpr ⟨mem_univ u, huF⟩
    have hvF := (mem_filter.mp hv).1
    have huv : u ≠ v := fun h => huF (h ▸ hvF)
    -- All 6 pairs {x, v} (x ∈ Q) must be 2-blocks in L (since |L.filter (card=2 ∧ v∈·)| = 6), but {u, v} ⊆ B!
    have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ (Q.erase u).image fun x => ({v, x} : Block13) := fun e he => by
      obtain ⟨heL, he2, hve⟩ := mem_filter.mp he
      obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp he2
      have hnotF := hno_in_F e heL he2
      have hu_ne_e : u ∉ e := fun hue => by
        have hBe : B ≠ e := fun h => by have := (mem_filter.mp (hCL hBC)).2; rw [h, he2] at this; omega
        have h2 : ({u, v} : Block13) ⊆ B ∩ e :=
          insert_subset (mem_inter.mpr ⟨huB, hue⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvB, hve⟩))
        have hle := (card_le_card h2).trans (hlin B (hCL_L hBC) e heL hBe)
        rw [card_pair huv] at hle; omega
      rcases (by simpa [heab] using hve : v = a ∨ v = b) with rfl | rfl
      · have hbQ : b ∈ Q := mem_sdiff.mpr ⟨mem_univ b, fun hbF => hnotF fun z hz => by
          rcases (by simpa [heab] using hz : z = v ∨ z = b) with rfl | rfl <;> assumption⟩
        have hbu : b ≠ u := fun h => hu_ne_e (by rw [heab, h]; exact mem_insert_of_mem (mem_singleton_self _))
        exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hbu, hbQ⟩, heab.symm⟩
      · have haQ : a ∈ Q := mem_sdiff.mpr ⟨mem_univ a, fun haF => hnotF fun z hz => by
          rcases (by simpa [heab] using hz : z = a ∨ z = v) with rfl | rfl <;> assumption⟩
        have hau : a ≠ u := fun h => hu_ne_e (by rw [heab, h]; exact mem_insert_self _ _)
        exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hau, haQ⟩, (heab.trans (pair_comm a v)).symm⟩
    have hle := (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem huQ, hQ6]))
    have h6 := (mem_filter.mp hv).2; omega
  -- Bound |F_need| ≤ 2 (if b₂ ∈ C) or ≤ 4 (if b₂ ∉ C)!
  have hbQ1 : ∀ B ∈ C, B.card = 4 → (B ∩ Q).card = 1 := fun B hBC hB4 => by
    have hdj : Disjoint (B ∩ Q) (B ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (B ∩ Q) ∪ (B ∩ F) = B := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ F <;> simp [hx]
    have := card_union_of_disjoint hdj; rw [hun, hB4, hBF3 B hBC] at this; omega
  have hFn_card_le : F_need.card ≤ if b₂ ∈ C then 2 else 4 := by
    have hdj1 : Disjoint F_need (b₁ ∩ F) := disjoint_left.mpr fun v hv1 hv2 => by
      have hsub := hFn_C_subF v hv1 b₁ hb1C (mem_inter.mp hv2).1
      obtain ⟨q, hq⟩ := card_pos.mp (by rw [hbQ1 b₁ hb1C hb1c]; omega : 0 < (b₁ ∩ Q).card)
      exact (mem_sdiff.mp (mem_inter.mp hq).2).2 (hsub (mem_inter.mp hq).1)
    by_cases hb2C : b₂ ∈ C
    · rw [if_pos hb2C]
      have hdj2 : Disjoint F_need (b₂ ∩ F) := disjoint_left.mpr fun v hv1 hv2 => by
        have hsub := hFn_C_subF v hv1 b₂ hb2C (mem_inter.mp hv2).1
        obtain ⟨q, hq⟩ := card_pos.mp (by rw [hbQ1 b₂ hb2C hb2c]; omega : 0 < (b₂ ∩ Q).card)
        exact (mem_sdiff.mp (mem_inter.mp hq).2).2 (hsub (mem_inter.mp hq).1)
      have hun_ge5 : 5 ≤ ((b₁ ∩ F) ∪ (b₂ ∩ F)).card := by
        have hint : ((b₁ ∩ F) ∩ (b₂ ∩ F)).card ≤ 1 :=
          (card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,
            (mem_inter.mp (mem_inter.mp hx).2).1⟩).trans (hlin b₁ hb1L b₂ hb2L hb12)
        have := card_union_add_card_inter (b₁ ∩ F) (b₂ ∩ F)
        rw [hBF3 b₁ hb1C, hBF3 b₂ hb2C] at this; omega
      have hle : (F_need ∪ ((b₁ ∩ F) ∪ (b₂ ∩ F))).card ≤ F.card :=
        card_le_card (union_subset (filter_subset _ _) (union_subset inter_subset_right inter_subset_right))
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdj1, hdj2⟩), hF7] at hle; omega
    · rw [if_neg hb2C]
      have hle : (F_need ∪ (b₁ ∩ F)).card ≤ F.card := card_le_card (union_subset (filter_subset _ _) inter_subset_right)
      rw [card_union_of_disjoint hdj1, hF7, hBF3 b₁ hb1C] at hle; omega
  -- Exact invariant value of I_total = ∑ c, (Qcov col c).card for ANY valid col!
  have hItot_eq : ∀ col : Block13 → Fin 8,
      (∀ e ∈ EQQ, Disjoint e (S (col e))) →
      (∀ e₁ ∈ EQQ, ∀ e₂ ∈ EQQ, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) →
      ∑ c : Fin 8, (Qcov col c).card = (∑ b ∈ L3, (b ∩ Q).card) + 2 * EQQ.card := fun col hd hp => by
    have hpt : ∀ c : Fin 8, (Qcov col c).card = (S c ∩ Q).card + 2 * (EQQ.filter fun e => col e = c).card := fun c => by
      let Ec := EQQ.filter fun e => col e = c
      have hdj : Disjoint (S c ∩ Q) (Ec.biUnion id) := disjoint_left.mpr fun u h1 h2 => by
        obtain ⟨e, heEc, hue⟩ := mem_biUnion.mp h2
        exact disjoint_left.mp ((mem_filter.mp heEc).2 ▸ hd e (mem_filter.mp heEc).1) hue (mem_inter.mp h1).1
      have hun : Qcov col c = (S c ∩ Q) ∪ Ec.biUnion id := by
        ext u; simp only [Qcov, Ec, mem_union, mem_inter, mem_filter, mem_biUnion, id_eq]
        constructor
        · rintro ⟨huQ, huS | ⟨e, heE, hec, hue⟩⟩
          · exact Or.inl ⟨huS, huQ⟩
          · exact Or.inr ⟨e, ⟨heE, hec⟩, hue⟩
        · rintro (⟨huS, huQ⟩ | ⟨e, ⟨heE, hec⟩, hue⟩)
          · exact ⟨huQ, Or.inl huS⟩
          · exact ⟨(mem_filter.mp heE).2.2 hue, Or.inr ⟨e, heE, hec, hue⟩⟩
      have hpw : (Ec : Set Block13).PairwiseDisjoint id := fun e1 h1 e2 h2 hne => by
        by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hx1, hx2⟩ := hnd
        exact hp e1 (mem_filter.mp h1).1 e2 (mem_filter.mp h2).1 hne ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
          ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
      rw [hun, card_union_of_disjoint hdj, card_biUnion hpw]
      have h2 : ∑ e ∈ Ec, (id e).card = 2 * Ec.card := by
        calc ∑ e ∈ Ec, e.card = ∑ _e ∈ Ec, 2 := sum_congr rfl fun e he => (mem_filter.mp (mem_filter.mp he).1).2.1
          _ = 2 * Ec.card := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [h2]
    rw [sum_congr rfl (fun c _ => hpt c), sum_add_distrib, ← mul_sum]
    refine congrArg₂ (· + ·) ?_ (congrArg (2 * ·) ?_)
    · -- ∑ c, (S c ∩ Q).card = ∑ b ∈ L3, (b ∩ Q).card!
      have hScQ : ∀ c : Fin 8, (S c ∩ Q).card = ∑ b ∈ L3.filter (fun b => ∃ hb : b ∈ L3, c8 ⟨b, hb⟩ = c), (b ∩ Q).card := fun c => by
        have heq : S c ∩ Q = (L3.filter fun b => ∃ hb : b ∈ L3, c8 ⟨b, hb⟩ = c).biUnion fun b => b ∩ Q := by
          ext x; simp only [S, mem_inter, mem_biUnion, id_eq]
          exact ⟨fun ⟨⟨b, hb, hxb⟩, hxQ⟩ => ⟨b, hb, hxb, hxQ⟩, fun ⟨b, hb, hxb, hxQ⟩ => ⟨⟨b, hb, hxb⟩, hxQ⟩⟩
        have hpw : ((L3.filter fun b => ∃ hb : b ∈ L3, c8 ⟨b, hb⟩ = c) : Set Block13).PairwiseDisjoint fun b => b ∩ Q :=
          fun a ha b hb hne => disjoint_left.mpr fun x h1 h2 => by
            obtain ⟨haL, _, hac⟩ := mem_filter.mp ha; obtain ⟨hbL, _, hbc⟩ := mem_filter.mp hb
            exact hc3_prop ⟨a, haL⟩ ⟨b, hbL⟩ (fun h => hne (Subtype.mk.inj h))
              ⟨x, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩
              (Fin.castSucc_injective 7 (hac.trans hbc.symm))
        rw [heq, card_biUnion hpw]
      rw [sum_congr rfl (fun c _ => hScQ c), ← sum_biUnion]
      · congr 1; ext b; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun ⟨_, hb, _, _⟩ => hb, fun hb => ⟨c8 ⟨b, hb⟩, hb, hb, rfl⟩⟩
      · intro c1 _ c2 _ hne; exact disjoint_left.mpr fun b h1 h2 => by
          obtain ⟨_, _, h1c⟩ := mem_filter.mp h1; obtain ⟨_, _, h2c⟩ := mem_filter.mp h2
          exact hne (h1c.symm.trans h2c)
    · rw [← card_biUnion]
      · congr 1; ext e; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨col e, h, rfl⟩⟩
      · intro c1 _ c2 _ hne; exact disjoint_left.mpr fun e h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  -- Compute ∑ b ∈ L3, (b ∩ Q).card + 2 * EQQ.card via fano_q_deg_identities!
  let ExtQ := Ext.filter fun b => b ⊆ Q
  have hsum_deg : 2 * EQQ.card + (∑ D ∈ Ext, (D ∩ Q).card) + (∑ D ∈ ExtQ, D.card) +
      (if b₂ ∈ C then 0 else (b₂ ∩ Q).card) = 30 := by
    have hsumQ : ∑ u ∈ Q, ((EQQ.filter fun e => u ∈ e).card + (Ext.filter fun b => u ∈ b).card +
        (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card + (Ext.filter fun b => u ∈ b ∧ b.card = 4).card) = 30 := by
      calc _ = ∑ _u ∈ Q, 5 := sum_congr rfl fun u hu => (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 u hu).1
        _ = 30 := by rw [sum_const, smul_eq_mul, hQ6]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at hsumQ
    have h1 : ∑ u ∈ Q, (EQQ.filter fun e => u ∈ e).card = 2 * EQQ.card := by
      simp_rw [card_filter]; rw [Finset.sum_comm]
      calc _ = ∑ e ∈ EQQ, e.card := sum_congr rfl fun e he => by
            have heq : Q.filter (fun u => u ∈ e) = e := by
              ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp he).2.2 h, h⟩⟩
            have hc := card_filter (fun u => u ∈ e) Q; rw [heq] at hc; exact hc.symm
        _ = ∑ _e ∈ EQQ, 2 := sum_congr rfl fun e he => (mem_filter.mp he).2.1
        _ = 2 * EQQ.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ u ∈ Q, (Ext.filter fun b => u ∈ b).card = ∑ D ∈ Ext, (D ∩ Q).card := by
      simp_rw [card_filter]; rw [Finset.sum_comm]
      refine sum_congr rfl fun D _ => ?_
      have heq : Q.filter (fun u => u ∈ D) = D ∩ Q := by ext u; simp only [mem_inter, mem_filter]; exact and_comm
      have hc := card_filter (fun u => u ∈ D) Q; rw [heq] at hc; exact hc.symm
    have h3 : ∑ u ∈ Q, (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card = ∑ D ∈ ExtQ, D.card := by
      have heq : ∀ u, (Ext.filter fun b => u ∈ b ∧ b ⊆ Q) = ExtQ.filter fun b => u ∈ b := fun u => by
        ext b; simp only [ExtQ, mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
      simp_rw [heq, card_filter]; rw [Finset.sum_comm]
      refine sum_congr rfl fun D hD => ?_
      have hDeq : Q.filter (fun u => u ∈ D) = D := by
        ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp hD).2 h, h⟩⟩
      have hc := card_filter (fun u => u ∈ D) Q; rw [hDeq] at hc; exact hc.symm
    have h4 : ∑ u ∈ Q, (Ext.filter fun b => u ∈ b ∧ b.card = 4).card = if b₂ ∈ C then 0 else (b₂ ∩ Q).card := by
      by_cases hb2C : b₂ ∈ C
      · rw [if_pos hb2C]; refine sum_eq_zero fun u _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun b hb => ?_)
        obtain ⟨hbE, _, hb4'⟩ := mem_filter.mp hb
        have hbL := (mem_filter.mp (mem_sdiff.mp hbE).1).1; have hbnC := (mem_sdiff.mp hbE).2
        have := hb3 b hbL (fun h => hbnC (h ▸ hb1C)) (fun h => hbnC (h ▸ hb2C)); omega
      · rw [if_neg hb2C]
        have heq : ∀ u, (Ext.filter fun b => u ∈ b ∧ b.card = 4).card = if u ∈ b₂ then 1 else 0 := fun u => by
          by_cases hu : u ∈ b₂
          · rw [if_pos hu]
            have hsing : Ext.filter (fun b => u ∈ b ∧ b.card = 4) = {b₂} :=
              eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb2L, by omega⟩, hb2C⟩, hu, hb2c⟩,
                fun b hb => by
                  obtain ⟨hbE, _, hb4'⟩ := mem_filter.mp hb
                  by_contra hne
                  have := hb3 b (mem_filter.mp (mem_sdiff.mp hbE).1).1 (fun h => (mem_sdiff.mp hbE).2 (h ▸ hb1C)) hne; omega⟩
            rw [hsing, card_singleton]
          · rw [if_neg hu, card_eq_zero, eq_empty_iff_forall_notMem]
            intro b hb; obtain ⟨hbE, hub, hb4'⟩ := mem_filter.mp hb
            have hne : b ≠ b₂ := fun h => hu (h ▸ hub)
            have := hb3 b (mem_filter.mp (mem_sdiff.mp hbE).1).1 (fun h => (mem_sdiff.mp hbE).2 (h ▸ hb1C)) hne; omega
        simp_rw [heq]
        have hbeq : Q.filter (fun u => u ∈ b₂) = b₂ ∩ Q := by ext u; simp only [mem_inter, mem_filter]; exact and_comm
        have hc := card_filter (fun u => u ∈ b₂) Q; rw [hbeq] at hc; exact hc.symm
    rw [h1, h2, h3, h4] at hsumQ; exact hsumQ
  have hsumC_Q : ∑ B ∈ C, (B ∩ Q).card = if b₂ ∈ C then 2 else 1 := by
    have hoth0 : ∀ B ∈ C, B ≠ b₁ → B ≠ b₂ → (B ∩ Q).card = 0 := fun B hBC h1 h2 => by
      have hB3 := hb3 B (hCL_L hBC) h1 h2
      have hBF3' : (B ∩ F).card = 3 := hBF3 B hBC
      have hdj : Disjoint (B ∩ Q) (B ∩ F) := disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hun : (B ∩ Q) ∪ (B ∩ F) = B := by ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ F <;> simp [hx]
      have := card_union_of_disjoint hdj; rw [hun] at this; omega
    by_cases hb2C : b₂ ∈ C
    · rw [if_pos hb2C, ← add_sum_erase _ _ hb1C, ← add_sum_erase _ _ (mem_erase.mpr ⟨hb12.symm, hb2C⟩)]
      have h0 : ∑ B ∈ (C.erase b₁).erase b₂, (B ∩ Q).card = 0 :=
        sum_eq_zero fun B hB => hoth0 B (mem_of_mem_erase (mem_of_mem_erase hB))
          (mem_erase.mp (mem_of_mem_erase hB)).1 (mem_erase.mp hB).1
      rw [h0, hbQ1 b₁ hb1C hb1c, hbQ1 b₂ hb2C hb2c]; rfl
    · rw [if_neg hb2C, ← add_sum_erase _ _ hb1C]
      have h0 : ∑ B ∈ C.erase b₁, (B ∩ Q).card = 0 :=
        sum_eq_zero fun B hB => hoth0 B (mem_of_mem_erase hB) (mem_erase.mp hB).1 (fun h => hb2C (h ▸ mem_of_mem_erase hB))
      rw [h0, hbQ1 b₁ hb1C hb1c, add_zero]
  have hsumL3_Q : ∑ b ∈ L3, (b ∩ Q).card = (if b₂ ∈ C then 2 else 1) + ∑ D ∈ Ext, (D ∩ Q).card := by
    have hun : C ∪ Ext = L3 := union_sdiff_of_subset hCL
    rw [← hun, sum_union disjoint_sdiff_self_right, hsumC_Q]
  let Itot : ℕ := (∑ b ∈ L3, (b ∩ Q).card) + 2 * EQQ.card
  -- Obtain (recolored if needed) col : Block13 → Fin 8 satisfying hI_bound!
  have hex_col : ∃ col : Block13 → Fin 8,
      (∀ e ∈ EQQ, Disjoint e (S (col e))) ∧
      (∀ e₁ ∈ EQQ, ∀ e₂ ∈ EQQ, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) ∧
      (∀ v ∈ F_need, (∑ c : Fin 8, (Qcov col c).card) + F_need.card ≤ 30 + ∑ c ∈ Fcols v, (Qcov col c).card) := by
    by_cases hle30 : Itot + F_need.card ≤ 30
    · exact ⟨col0, hcol0_disj, hcol0_prop, fun v _ => by rw [hItot_eq col0 hcol0_disj hcol0_prop]; omega⟩
    · have hExtQ_ge3 : 3 * ExtQ.card ≤ ∑ D ∈ ExtQ, D.card := by
        calc 3 * ExtQ.card = ∑ _D ∈ ExtQ, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ D ∈ ExtQ, D.card := sum_le_sum fun D hD => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hD).1).1).2
      have hItot_formula : Itot + (∑ D ∈ ExtQ, D.card) + (if b₂ ∈ C then 0 else (b₂ ∩ Q).card) =
          30 + (if b₂ ∈ C then 2 else 1) := by
        dsimp only [Itot]; rw [hsumL3_Q]; omega
      have hb2Q_ge3 : b₂ ∉ C → 3 ≤ (b₂ ∩ Q).card := fun hb2nC => by
        have hF1 : (b₂ ∩ F).card ≤ 1 := hDF1 b₂ (mem_filter.mpr ⟨hb2L, by omega⟩) hb2nC
        have hdj : Disjoint (b₂ ∩ Q) (b₂ ∩ F) := disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        have hun : (b₂ ∩ Q) ∪ (b₂ ∩ F) = b₂ := by ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ F <;> simp [hx]
        have := card_union_of_disjoint hdj; rw [hun, hb2c] at this; omega
      have hsumExt_le : ∑ D ∈ Ext, (D ∩ Q).card ≤ 2 * Ext.card + ExtQ.card + (if b₂ ∈ C then 0 else 1) := by
        have hpt : ∀ D ∈ Ext, (D ∩ Q).card ≤ 2 + (if D ∈ ExtQ then 1 else 0) + (if D = b₂ then 1 else 0) := fun D hD => by
          have hDL3 := (mem_sdiff.mp hD).1; have hDnC := (mem_sdiff.mp hD).2
          have hDle4 : D.card ≤ if D = b₂ then 4 else 3 := by
            by_cases h2 : D = b₂; rw [if_pos h2, h2, hb2c]; rw [if_neg h2]
            exact hb3 D (mem_filter.mp hDL3).1 (fun h => hDnC (h ▸ hb1C)) h2
          by_cases hQ : D ∈ ExtQ
          · rw [if_pos hQ]; have := card_le_card (inter_subset_left (s₁ := D) (s₂ := Q)); split_ifs at hDle4 ⊢ <;> omega
          · rw [if_neg hQ]
            have hnotQ : ¬ D ⊆ Q := fun h => hQ (mem_filter.mpr ⟨hD, h⟩)
            obtain ⟨f, hfD, hfnQ⟩ := Finset.not_subset.mp hnotQ
            have hfF : f ∈ F := by by_contra h; exact hfnQ (mem_sdiff.mpr ⟨mem_univ f, h⟩)
            have hdj : Disjoint (D ∩ Q) (D ∩ F) := disjoint_left.mpr fun x h1 h2 =>
              (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
            have hun : (D ∩ Q) ∪ (D ∩ F) = D := by ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ F <;> simp [hx]
            have := card_union_of_disjoint hdj; rw [hun] at this
            have hpos : 1 ≤ (D ∩ F).card := card_pos.mpr ⟨f, mem_inter.mpr ⟨hfD, hfF⟩⟩
            split_ifs at hDle4 ⊢ <;> omega
        calc ∑ D ∈ Ext, (D ∩ Q).card
            ≤ ∑ D ∈ Ext, (2 + (if D ∈ ExtQ then 1 else 0) + (if D = b₂ then 1 else 0)) := sum_le_sum hpt
          _ = 2 * Ext.card + ExtQ.card + ∑ D ∈ Ext, (if D = b₂ then 1 else 0) := by
                rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
                have hE : ∑ D ∈ Ext, (if D ∈ ExtQ then 1 else 0) = ExtQ.card := by
                  have hEeq : Ext.filter (fun D => D ∈ ExtQ) = ExtQ := by
                    ext D; simp only [ExtQ, mem_filter]
                    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1, h2⟩⟩
                  have hc := card_filter (fun D => D ∈ ExtQ) Ext; rw [hEeq] at hc; exact hc.symm
                rw [hE]
          _ ≤ 2 * Ext.card + ExtQ.card + (if b₂ ∈ C then 0 else 1) := by
                refine Nat.add_le_add_left ?_ _
                by_cases hb2C : b₂ ∈ C
                · rw [if_pos hb2C, sum_eq_zero]; intro D hD; rw [if_neg (fun h : D = b₂ => (mem_sdiff.mp hD).2 (h.symm ▸ hb2C))]
                · rw [if_neg hb2C]
                  have hle1 : ∑ D ∈ Ext, (if D = b₂ then 1 else 0) = (Ext.filter fun D => D = b₂).card := (card_filter _ _).symm
                  rw [hle1]
                  exact (card_le_card fun D hD => mem_singleton.mpr (mem_filter.mp hD).2).trans (by simp)
      by_cases hle32 : Itot + F_need.card ≤ 32
      · -- target = 2! Show F_need.card ≤ EQQ.card!
        have hEQQ_ge : F_need.card * (2 / 2) ≤ EQQ.card := by
          by_cases hb2C : b₂ ∈ C
          · simp only [hb2C, ↓reduceIte, add_zero] at hFn_card_le hItot_formula hsumExt_le
            have hExtQ_le1 : ExtQ.card ≤ 1 := by omega
            dsimp only [Itot] at hle30; rw [hsumL3_Q, if_pos hb2C] at hle30; omega
          · simp only [hb2C, ↓reduceIte] at hFn_card_le hItot_formula hsumExt_le
            have h3 := hb2Q_ge3 hb2C
            have hExtQ0 : ExtQ.card = 0 := by omega
            dsimp only [Itot] at hle30; rw [hsumL3_Q, if_neg hb2C] at hle30; omega
        obtain ⟨col, hcd, hcp, hge2⟩ := fano_recolor_eqq_for_Fneed L hlin C hCL hF7 hBF3 hDF1 c3 hc3_prop
          F_need (filter_subset _ _) hFn_C_subF 2 (Or.inl rfl) hEQQ_ge col0 hcol0_disj hcol0_prop
        exact ⟨col, hcd, hcp, fun v hv => by
          rw [hItot_eq col hcd hcp]
          have h2 : 2 ≤ ∑ c ∈ Fcols v, (Qcov col c).card := hge2 v hv; omega⟩
      · -- target = 4 (ONLY possible when b₂ ∈ C and ExtQ = ∅, Itot + F_need.card ≤ 34)!
        have hb2C : b₂ ∈ C := by
          by_contra hb2nC; simp only [hb2nC, ↓reduceIte] at hFn_card_le hItot_formula
          have := hb2Q_ge3 hb2nC; omega
        simp only [hb2C, ↓reduceIte, add_zero] at hFn_card_le hItot_formula hsumExt_le
        have hExtQ0 : ExtQ.card = 0 := by omega
        have hle34 : Itot + F_need.card ≤ 34 := by omega
        have hEQQ_ge : F_need.card * (4 / 2) ≤ EQQ.card := by
          dsimp only [Itot] at hle32; rw [hsumL3_Q, if_pos hb2C] at hle32; omega
        obtain ⟨col, hcd, hcp, hge4⟩ := fano_recolor_eqq_for_Fneed L hlin C hCL hF7 hBF3 hDF1 c3 hc3_prop
          F_need (filter_subset _ _) hFn_C_subF 4 (Or.inr rfl) hEQQ_ge col0 hcol0_disj hcol0_prop
        exact ⟨col, hcd, hcp, fun v hv => by
          rw [hItot_eq col hcd hcp]
          have h4 : 4 ≤ ∑ c ∈ Fcols v, (Qcov col c).card := hge4 v hv; omega⟩
  obtain ⟨col, hcol_disj, hcol_prop, hI_bound⟩ := hex_col
  -- Call k8_build_MQF!
  obtain ⟨s, MQF0, hsW, h0_sub, h0_match, h0_disjS, h0_disjE, h0_pdisj, h0_cnt⟩ :=
    k8_build_MQF L hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3
      C hCL hC7 hF7 hBF3 hDF1 hb1C c3 hc3_prop hstruct col hcol_disj hcol_prop
  -- Call k8_cover_Fneed!
  let req (u : Fin 13) : ℕ := if u = s then 2 - dExtF u else 3 - dExtF u
  obtain ⟨MQF, hM_sub, hM_match, hM_disjS, hM_disjE, _, hM_req, hM_Fn⟩ :=
    k8_cover_Fneed L hlin C hCL hF7 hBF3 hDF1 c3 hc3_prop col W hW_subQ req MQF0
      h0_sub h0_match h0_disjS h0_disjE h0_pdisj (fun u hu => le_of_eq (h0_cnt u hu).symm) hI_bound
  -- Close hMcore with k = 8, c8, N c = EQQ_c ∪ MQF c, star_acyclic on insert s F!
  let N : Fin 8 → Finset Block13 := fun c => (EQQ.filter fun e => col e = c) ∪ MQF c
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  apply hnoMAF
  refine ⟨8, c8, N, fun A B hAB hint heq => hc3_prop A B hAB hint (Fin.castSucc_injective 7 heq), ?_, ?_, ?_, ?_⟩
  · intro c e1 h1 e2 h2 hne
    rcases mem_union.mp h1 with h1Q | h1F <;> rcases mem_union.mp h2 with h2Q | h2F
    · by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hx1, hx2⟩ := hnd
      exact hcol_prop e1 (mem_filter.mp h1Q).1 e2 (mem_filter.mp h2Q).1 hne ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
        ((mem_filter.mp h1Q).2.trans (mem_filter.mp h2Q).2.symm)
    · exact (hM_disjE c e2 h2F e1 (mem_filter.mp h1Q).1 (mem_filter.mp h1Q).2).symm
    · exact hM_disjE c e1 h1F e2 (mem_filter.mp h2Q).1 (mem_filter.mp h2Q).2
    · exact hM_match c e1 h1F e2 h2F hne
  · intro A e he
    have hAS : A.1 ⊆ S (c8 A) := fun x hx => mem_biUnion.mpr ⟨A.1, mem_filter.mpr ⟨A.2, A.2, rfl⟩, hx⟩
    rcases mem_union.mp he with hQ | hF
    · exact (hcol_disj e (mem_filter.mp hQ).1).symm.mono_left ((mem_filter.mp hQ).2.symm ▸ hAS)
    · exact (hM_disjS (c8 A) e hF).symm.mono_left hAS
  · -- Degree bound: ∀ v, 8 + rem(v) ≤ 13 (i.e. rem(v) ≤ 5)!
    have hrem_Q : ∀ v ∈ Q, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
        ((EQF.filter fun e => v ∈ e) \ Finset.univ.biUnion MQF).card := fun v hvQ => by
      refine card_le_card fun e he => ?_
      obtain ⟨he2v, hnotN⟩ := mem_sdiff.mp he
      obtain ⟨heL, he2, hve⟩ := mem_filter.mp he2v
      have hnotQ : ¬ e ⊆ Q := fun hsq => hnotN (mem_biUnion.mpr ⟨col e, mem_univ _,
        mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, hsq⟩, rfl⟩)⟩)
      have hnotF : ¬ e ⊆ F := fun hsf => (mem_sdiff.mp hvQ).2 (hsf hve)
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, hnotQ, hnotF⟩, hve⟩, fun hMQ => ?_⟩
      obtain ⟨c, _, hc⟩ := mem_biUnion.mp hMQ
      exact hnotN (mem_biUnion.mpr ⟨c, mem_univ _, mem_union_right _ hc⟩)
    intro v
    have hM_le : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card :=
      card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
    by_cases hvF : v ∈ F
    · have hle6 := hd2F_le6 v hvF
      by_cases hvFn : v ∈ F_need
      · obtain ⟨c, e, heM, hve⟩ := hM_Fn v hvFn
        have heEQF := hM_sub c heM
        have he_in : e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heEQF).1, (mem_filter.mp heEQF).2.1, hve⟩,
            mem_biUnion.mpr ⟨c, mem_univ _, mem_union_right _ heM⟩⟩
        have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
        have hpos : 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := card_pos.mpr ⟨e, he_in⟩
        omega
      · have hne6 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≠ 6 := fun h => hvFn (mem_filter.mpr ⟨hvF, h⟩)
        have hsd := card_le_card (sdiff_subset (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := Finset.univ.biUnion N))
        omega
    · have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_univ v, hvF⟩
      have h1 := hrem_Q v hvQ
      have hid2 := (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 v hvQ).2
      have hsd := card_sdiff_add_card_inter (EQF.filter fun e => v ∈ e) (Finset.univ.biUnion MQF)
      by_cases hvW : v ∈ W
      · have hreq := hM_req v hvW
        have hle5 : ((EQF.filter fun e => v ∈ e) \ Finset.univ.biUnion MQF).card ≤ 5 := by
          dsimp only [req, dExtF, EQF, Ext, L3, Q, F] at hreq hsd hid2 ⊢
          split_ifs at hreq <;> omega
        omega
      · -- v ∈ Q \ W => v ∈ b₁ (or b₂ ∈ C), so 1 ≤ (C.filter (v ∈ ·)).card => |EQF_v| ≤ 4!
        have hCpos : 1 ≤ (C.filter fun B => v ∈ B).card := by
          dsimp only [W] at hvW
          by_cases hb2C : b₂ ∈ C
          · rw [if_pos hb2C] at hvW
            have hv12 : v ∈ b₁ ∪ b₂ := by by_contra h; exact hvW (mem_sdiff.mpr ⟨hvQ, h⟩)
            rcases mem_union.mp hv12 with h1 | h2
            · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb1C, h1⟩⟩
            · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb2C, h2⟩⟩
          · rw [if_neg hb2C] at hvW
            have hv1 : v ∈ b₁ := by by_contra h; exact hvW (mem_sdiff.mpr ⟨hvQ, h⟩)
            exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb1C, hv1⟩⟩
        dsimp only [EQF, Ext, L3, Q, F] at hsd hid2 h1 ⊢
        omega
  · -- Acyclicity: every tight vertex (8 + rem(v) = 13) lies in insert s F!
    have hT_sub : (Finset.univ.filter fun v : Fin 13 =>
        8 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) ⊆ insert s F := by
      intro v hv
      have h13 := (mem_filter.mp hv).2
      by_cases hvF : v ∈ F
      · exact mem_insert_of_mem hvF
      · by_cases hvs : v = s
        · exact hvs ▸ mem_insert_self s F
        · exfalso
          have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_univ v, hvF⟩
          have hM_le : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
              ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card :=
            card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
          have hrem_le : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
              ((EQF.filter fun e => v ∈ e) \ Finset.univ.biUnion MQF).card := by
            refine card_le_card fun e he => ?_
            obtain ⟨he2v, hnotN⟩ := mem_sdiff.mp he
            obtain ⟨heL, he2, hve⟩ := mem_filter.mp he2v
            have hnotQ : ¬ e ⊆ Q := fun hsq => hnotN (mem_biUnion.mpr ⟨col e, mem_univ _,
              mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, hsq⟩, rfl⟩)⟩)
            have hnotF : ¬ e ⊆ F := fun hsf => hvF (hsf hve)
            refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, hnotQ, hnotF⟩, hve⟩, fun hMQ => ?_⟩
            obtain ⟨c, _, hc⟩ := mem_biUnion.mp hMQ
            exact hnotN (mem_biUnion.mpr ⟨c, mem_univ _, mem_union_right _ hc⟩)
          have hid2 := (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 v hvQ).2
          have hsd := card_sdiff_add_card_inter (EQF.filter fun e => v ∈ e) (Finset.univ.biUnion MQF)
          by_cases hvW : v ∈ W
          · have hreq := hM_req v hvW
            dsimp only [req, dExtF, EQF, Ext, L3, Q, F] at hreq hsd hid2 hrem_le ⊢
            rw [if_neg hvs] at hreq; omega
          · have hCpos : 1 ≤ (C.filter fun B => v ∈ B).card := by
              dsimp only [W] at hvW
              by_cases hb2C : b₂ ∈ C
              · rw [if_pos hb2C] at hvW
                have hv12 : v ∈ b₁ ∪ b₂ := by by_contra h; exact hvW (mem_sdiff.mpr ⟨hvQ, h⟩)
                rcases mem_union.mp hv12 with h1 | h2
                · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb1C, h1⟩⟩
                · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb2C, h2⟩⟩
              · rw [if_neg hb2C] at hvW
                have hv1 : v ∈ b₁ := by by_contra h; exact hvW (mem_sdiff.mpr ⟨hvQ, h⟩)
                exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb1C, hv1⟩⟩
            dsimp only [EQF, Ext, L3, Q, F] at hsd hid2 hrem_le ⊢; omega
    intro B hBT hBne
    exact star_acyclic ((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N)
      (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) (insert s F) s
      (fun e he hesub => by
        by_contra hns
        have heM := (mem_filter.mp (mem_sdiff.mp he).1).1
        have he2 := (mem_filter.mp (mem_sdiff.mp he).1).2
        exact hno_in_F e (hML heM) he2 fun x hx =>
          (mem_insert.mp (hesub hx)).resolve_left (fun h => hns (h ▸ hx)))
      B (hBT.trans hT_sub) hBne

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-- `H1`: Stage 1 `EQQ` `Fin 8`-coloring for `k_4 = 1` (`b₁ ∈ C`, `b₂ ∉ C`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) → (∀ b ∈ L, b.card ≤ 4) → L3.card ≤ 13 →
  ∀ (b₁ b₂ : Finset (Fin 13)), b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → b₁.card = 4 → b₂.card = 4 →
  (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∀ (C : Finset (Finset (Fin 13))), C ⊆ L3 → C.card = 7 →
  let F := univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
  F.card = 7 → (∀ B ∈ C, (B ∩ F).card = 3) → (∀ D ∈ L3, D ∉ C → (D ∩ F).card ≤ 1) →
  b₁ ∈ C → b₂ ∉ C → ∀ (c3 : ↑L3 → Fin 7),
  let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ univ \ F
  let S c := (L3.filter fun b => ∃ hb : b ∈ L3, Fin.castSucc (c3 ⟨b, hb⟩) = c).biUnion id
  ∃ col : Finset (Fin 13) → Fin 8, (∀ e ∈ EQQ, Disjoint e (S (col e))) ∧
    (∀ e₁ ∈ EQQ, ∀ e₂ ∈ EQQ, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂)

/-- `H2`: Stage 1 `EQQ` `Fin 8`-coloring for `k_4 = 2` Case 1 (`|W_hi| ≥ 3`) or Hall-fail. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) → (∀ b ∈ L, b.card ≤ 4) → L3.card ≤ 13 →
  ∀ (b₁ b₂ : Finset (Fin 13)), b₁ ≠ b₂ → b₁.card = 4 → b₂.card = 4 →
  (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∀ (C : Finset (Finset (Fin 13))), C ⊆ L3 → C.card = 7 →
  let F := univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
  let Q := univ \ F
  let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
  let W := Q \ (b₁ ∪ b₂)
  F.card = 7 → (∀ B ∈ C, (B ∩ F).card = 3) → (∀ D ∈ L3, D ∉ C → (D ∩ F).card ≤ 1) →
  b₁ ∈ C → b₂ ∈ C → ∀ (c3 : ↑L3 → Fin 7),
  (3 ≤ (W.filter fun w => 2 ≤ ((EQQ.filter fun e => e ⊆ W).filter fun e => w ∈ e).card).card ∨
    ∀ D ∈ L3 \ C, (D ∩ b₁).Nonempty ∧ (D ∩ b₂).Nonempty) →
  let S c := (L3.filter fun b => ∃ hb : b ∈ L3, Fin.castSucc (c3 ⟨b, hb⟩) = c).biUnion id
  ∃ col : Finset (Fin 13) → Fin 8, (∀ e ∈ EQQ, Disjoint e (S (col e))) ∧
    (∀ e₁ ∈ EQQ, ∀ e₂ ∈ EQQ, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂)

/-- `H3`: Stage 1 `EQQ` `Fin 8`-coloring for `k_4 = 2` Case 2 (`|W_hi| ≤ 2`, Hall-pass `c3`). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) → (∀ b ∈ L, b.card ≤ 4) → L3.card ≤ 13 →
  ∀ (b₁ b₂ : Finset (Fin 13)), b₁ ≠ b₂ → b₁.card = 4 → b₂.card = 4 →
  (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∀ (C : Finset (Finset (Fin 13))), C ⊆ L3 → C.card = 7 →
  let F := univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
  let Q := univ \ F
  let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
  let W := Q \ (b₁ ∪ b₂)
  F.card = 7 → (∀ B ∈ C, (B ∩ F).card = 3) → (∀ D ∈ L3, D ∉ C → (D ∩ F).card ≤ 1) →
  b₁ ∈ C → b₂ ∈ C → ∀ (c3 : ↑L3 → Fin 7),
  (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∀ c : Fin 7, ((L3 \ C).filter fun D => ∃ A : ↑L3, A.1 = D ∧ c3 A = c).card ≤ 1) →
  (W.filter fun w => 2 ≤ ((EQQ.filter fun e => e ⊆ W).filter fun e => w ∈ e).card).card ≤ 2 →
  let S c := (L3.filter fun b => ∃ hb : b ∈ L3, Fin.castSucc (c3 ⟨b, hb⟩) = c).biUnion id
  ∃ col : Finset (Fin 13) → Fin 8, (∀ e ∈ EQQ, Disjoint e (S (col e))) ∧
    (∀ e₁ ∈ EQQ, ∀ e₂ ∈ EQQ, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂)

set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hb4 hL3_le13 hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 C hCL hC7 F hF7 hBF3 hDF1 hb1C c3 hc3_prop cnt hstruct
  have hstruct' :
      (∀ c : Fin 7, (((L.filter fun b => 3 ≤ b.card) \ C).filter fun D =>
          ∃ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 = D ∧ c3 A = c).card ≤ 1) ∨
      (b₂ ∈ C ∧ ∃ c0 : Fin 7,
        (((L.filter fun b => 3 ≤ b.card) \ C).filter fun D =>
          ∃ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 = D ∧ c3 A = c0).card = 2 ∧
        ∀ c : Fin 7, c ≠ c0 → (((L.filter fun b => 3 ≤ b.card) \ C).filter fun D =>
          ∃ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 = D ∧ c3 A = c).card ≤ 1) := by
    rcases hstruct with hpass | ⟨hb2C, _, c0, hc0, hoth⟩
    · exact Or.inl hpass
    · exact Or.inr ⟨hb2C, c0, hc0, hoth⟩
  have hcol0 : ∃ col : Block13 → Fin 8,
      (∀ e ∈ L.filter fun e => e.card = 2 ∧
          e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
        Disjoint e (((L.filter fun b => 3 ≤ b.card).filter fun b =>
          ∃ hb : b ∈ L.filter fun b => 3 ≤ b.card, Fin.castSucc (c3 ⟨b, hb⟩) = col e).biUnion id)) ∧
      (∀ e₁ ∈ L.filter fun e => e.card = 2 ∧
          e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
        ∀ e₂ ∈ L.filter fun e => e.card = 2 ∧
          e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3),
        e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
    by_cases hb2C : b₂ ∈ C
    · by_cases hhi3 : 3 ≤ (((Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)) \ (b₁ ∪ b₂)).filter
      fun w => 2 ≤ (((L.filter fun e => e.card = 2 ∧ e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).filter
        fun e => e ⊆ (Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)) \ (b₁ ∪ b₂)).filter
        fun e => w ∈ e).card).card
      · exact h2 L hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C hb2C c3 (Or.inl hhi3)
      · have hle2 : (((Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)) \ (b₁ ∪ b₂)).filter
      fun w => 2 ≤ (((L.filter fun e => e.card = 2 ∧ e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).filter
        fun e => e ⊆ (Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)) \ (b₁ ∪ b₂)).filter
        fun e => w ∈ e).card).card ≤ 2 := by omega
        rcases hstruct with hpass | ⟨_, hhit12, _, _, _⟩
        · exact h3 L hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C hb2C c3 hc3_prop hpass hle2
        · exact h2 L hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C hb2C c3 (Or.inr hhit12)
    · exact h1 L hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C hb2C c3
  obtain ⟨col0, hcol0_disj, hcol0_prop⟩ := hcol0
  exact close_fano_stage2_k8 L hsize hlin hcov hb4 hL3_le13 hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C c3 hc3_prop hstruct' col0 hcol0_disj hcol0_prop

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

end
