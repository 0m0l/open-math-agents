import FormalConjectures.ErdosProblems.«61»
import Mathlib

open Finset Filter SimpleGraph
open scoped BigOperators Classical

namespace OMA.E61

noncomputable section

private def Fits {V : Type*} (G : SimpleGraph V) (b : Bool) (x y : V) : Prop :=
  if b then G.Adj x y else ¬ G.Adj x y

private def Sparse {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (p m : ℕ) : Prop :=
  ∃ A ⊆ S, ∃ B ⊆ S, ∃ b : Bool, Disjoint A B ∧ m ≤ A.card ∧ m ≤ B.card ∧
    ∀ x ∈ A, p * (B.filter (Fits G b x)).card ≤ B.card

private lemma pat_or_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (p m : ℕ)
    (hp : 0 < p) (hm : 0 < m) :
    ∀ {l : ℕ} (H : SimpleGraph (Fin l)) (A : Fin l → Finset V),
      (∀ i, A i ⊆ S ∧ (l + 1) * m * p ^ l ≤ (A i).card) → Pairwise (fun i j => Disjoint (A i) (A j)) →
      (∃ f : Fin l ↪ V, (∀ i, f i ∈ A i) ∧ H = G.comap f) ∨ Sparse G S p m := by
  classical
  intro l; induction l with
  | zero => exact fun _ _ _ _ => Or.inl ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | succ l ih =>
    intro H A hA hd
    let b (j : Fin l) := decide (H.Adj 0 j.succ)
    let gd (x : V) (j : Fin l) := (A j.succ).filter (Fits G (b j) x)
    have hgd x j : gd x j ⊆ A j.succ := filter_subset _ _
    have hsp x j y (hy : y ∈ gd x j) : G.Adj x y ↔ H.Adj 0 j.succ := by
      have := (mem_filter.1 hy).2; by_cases h : H.Adj 0 j.succ <;> simp_all [Fits, b]
    by_cases hex : ∃ x ∈ A 0, ∀ j, (A j.succ).card ≤ p * (gd x j).card
    · obtain ⟨x, hx, hxg⟩ := hex
      have hc j : (l + 1) * m * p ^ l ≤ (gd x j).card := Nat.le_of_mul_le_mul_left (by
        calc p * ((l + 1) * m * p ^ l) ≤ (l + 1 + 1) * m * p ^ (l + 1) := by
              rw [pow_succ]
              simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_right (p ^ l * p) (Nat.mul_le_mul_right m (by omega : l + 1 ≤ l + 1 + 1))
          _ ≤ (A j.succ).card := (hA _).2
          _ ≤ _ := hxg j) hp
      obtain ⟨f, hf, hfg⟩ | hs := ih (H.comap Fin.succ) (gd x) (fun i => ⟨(hgd x i).trans (hA _).1, hc i⟩)
        (fun i j hij => (hd fun h => hij (Fin.succ_inj.1 h)).mono (hgd x i) (hgd x j))
      · left
        let g : Fin (l + 1) → V := Fin.cons x f
        have hg i : g i ∈ A i := Fin.cases hx (fun i => hgd x i (hf i)) i
        refine ⟨⟨g, fun i j hij => by by_contra! hne; exact Finset.disjoint_left.1 (hd hne) (hg i) (hij ▸ hg j)⟩, hg, ?_⟩
        ext i j; change H.Adj i j ↔ G.Adj (g i) (g j)
        induction i using Fin.cases with
        | zero => induction j using Fin.cases with | zero => simp [g] | succ j => exact (hsp x j (f j) (hf j)).symm
        | succ i => induction j using Fin.cases with
          | zero => exact (H.adj_comm _ _).trans ((hsp x i (f i) (hf i)).symm.trans (G.adj_comm _ _))
          | succ j => change (H.comap Fin.succ).Adj i j ↔ (G.comap f).Adj i j; rw [hfg]
      · exact Or.inr hs
    · right
      let bad (j : Fin l) := (A 0).filter fun x => p * (gd x j).card < (A j.succ).card
      have hcov : A 0 ⊆ univ.biUnion bad := fun x hx => by
        simp only [not_exists, not_and, not_forall, not_le] at hex
        obtain ⟨j, hj⟩ := hex x hx; exact mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨hx, hj⟩⟩
      have hsz i : (l + 1 + 1) * m ≤ (A i).card := (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hp)).trans (hA i).2
      obtain ⟨j, hj⟩ : ∃ j, m ≤ (bad j).card := by
        by_contra! h
        have hb := (card_le_card hcov).trans card_biUnion_le
        have hu : ∑ j, (bad j).card ≤ l * m := by simpa using sum_le_sum (s := (univ : Finset (Fin l))) fun j _ => (h j).le
        have := hsz 0; nlinarith
      exact ⟨bad j, (filter_subset _ _).trans (hA 0).1, A j.succ, (hA _).1, b j,
        (hd (Fin.succ_ne_zero j).symm).mono_left (filter_subset _ _), hj,
        (Nat.le_mul_of_pos_left _ (by omega)).trans (hsz _), fun x hx => (mem_filter.1 hx).2.le⟩

private def Hom {V : Type*} (G : SimpleGraph V) (b : Bool) (A : Finset V) : Prop := Set.Pairwise (A : Set V) (Fits G b)
private def OrdW {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (d : ℕ) (b : Bool) : Prop :=
  ∃ A ⊆ S, ∃ B ⊆ S, Hom G b A ∧ Hom G (!b) B ∧ d ≤ A.card * B.card
private def thr (l t : ℕ) := 2 ^ (2 * (l + 2) * (t + 1) ^ 2)

private lemma orient {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {b : Bool} {d : ℕ}
    (h : OrdW G S d b) : ∀ c, OrdW G S d c := fun c => by
  by_cases hcb : c = b
  · simpa [hcb] using h
  · have : c = !b := by cases b <;> cases c <;> simp_all
    subst c; obtain ⟨A, hA, B, hB, h1, h2, h3⟩ := h
    exact ⟨B, hB, A, hA, h2, by simpa using h1, by simpa [mul_comm] using h3⟩

private lemma witnesses {V : Type*} [DecidableEq V] (G : SimpleGraph V) {l : ℕ} (H : SimpleGraph (Fin l)) :
    ∀ t (S : Finset V), (¬∃ f : Fin l ↪ V, (∀ i, f i ∈ S) ∧ H = G.comap f) → thr l t ≤ S.card → ∀ c, OrdW G S (2 ^ t) c := by
  classical
  intro t; induction t with
  | zero =>
    intro S _ hS b
    obtain ⟨x, hx⟩ := card_pos.1 ((pow_pos (by decide) _).trans_le hS)
    exact ⟨{x}, singleton_subset_iff.2 hx, {x}, singleton_subset_iff.2 hx, by simp [Hom], by simp [Hom], by simp⟩
  | succ t ih =>
    intro S hf hS
    have ht : 0 < thr l t := pow_pos (by decide) _
    have inh (A : Finset V) (hA : A ⊆ S) : ¬∃ f : Fin l ↪ V, (∀ i, f i ∈ A) ∧ H = G.comap f := fun ⟨f, h1, h2⟩ => hf ⟨f, fun i => hA (h1 i), h2⟩
    have hstep : l * ((l + 1) * (2 * thr l t) * (2 ^ (t + 2)) ^ l) ≤ thr l (t + 1) := calc
      _ ≤ 2 ^ l * (2 ^ l * (2 * thr l t) * (2 ^ (t + 2)) ^ l) :=
          Nat.mul_le_mul l.lt_two_pow_self.le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l.lt_two_pow_self))
      _ = 2 ^ (l + l + 1 + 2 * (l + 2) * (t + 1) ^ 2 + (t + 2) * l) := by rw [← pow_mul]; simp only [thr, pow_add, pow_one]; ac_rfl
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hsp : Sparse G S (2 ^ (t + 2)) (2 * thr l t) := by
      let m' := (l + 1) * (2 * thr l t) * (2 ^ (t + 2)) ^ l
      let e : Fin l × Fin m' ↪ S := finProdFinEquiv.toEmbedding.trans
        ((Fin.castLEEmb (hstep.trans hS)).trans (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.toEmbedding)
      let E : Fin l × Fin m' ↪ V := e.trans ⟨Subtype.val, Subtype.val_injective⟩
      let Ap (i : Fin l) := univ.map ⟨fun j => E (i, j), fun _ _ hxy => congrArg Prod.snd (E.injective hxy)⟩
      obtain ⟨f, h1, h2⟩ | hs := pat_or_pair G S (2 ^ (t + 2)) (2 * thr l t) (by positivity) (by positivity) H Ap
        (fun i => ⟨fun x hx => by obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hx; exact (e (i, j)).2, by simp [Ap, m']⟩)
        (fun i j hne => disjoint_left.2 fun x hx hy => by
          obtain ⟨u, _, hu⟩ := Finset.mem_map.1 hx; obtain ⟨v, _, hv⟩ := Finset.mem_map.1 hy
          exact hne (congrArg Prod.fst (E.injective (hu.trans hv.symm))))
      · exact (hf ⟨f, fun i => by obtain ⟨j, _, hj⟩ := Finset.mem_map.1 (h1 i); exact hj ▸ (e (i, j)).2, h2⟩).elim
      · exact hs
    obtain ⟨A, hA, B, hB, b, hAB, ha, hbb, hbad⟩ := hsp
    obtain ⟨X, hX, Y, hY, hx, hy, hXY⟩ := ih A (inh A hA) (by omega) (!b)
    by_cases hxB : 2 ^ (t + 1) ≤ X.card * Y.card
    · exact orient ⟨X, hX.trans hA, Y, hY.trans hA, hx, hy, hxB⟩
    have hYc : 1 ≤ Y.card := by
      by_contra! hh; rw [show Y.card = 0 by omega, mul_zero] at hXY; exact (not_lt_of_ge hXY) (by positivity)
    have hXc : X.card ≤ 2 ^ (t + 1) := (Nat.le_mul_of_pos_right _ hYc).trans (le_of_not_ge hxB)
    let bad := X.biUnion fun x => B.filter (Fits G b x)
    have hsub : bad ⊆ B := fun y hy => by obtain ⟨_, _, h⟩ := mem_biUnion.1 hy; exact (mem_filter.1 h).1
    have hb : 2 * 2 ^ (t + 1) * bad.card ≤ 2 ^ (t + 1) * B.card := calc
      _ ≤ 2 * 2 ^ (t + 1) * ∑ x ∈ X, (B.filter (Fits G b x)).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ x ∈ X, 2 * 2 ^ (t + 1) * (B.filter (Fits G b x)).card := mul_sum ..
      _ ≤ ∑ _ ∈ X, B.card := sum_le_sum fun x hm => by simpa [pow_succ, mul_comm] using hbad x (hX hm)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right B.card hXc
    have h2b : 2 * bad.card ≤ B.card := Nat.le_of_mul_le_mul_left (show 2 ^ (t + 1) * (2 * bad.card) ≤ 2 ^ (t + 1) * B.card by linarith) (by positivity)
    let B' := B \ bad
    have hB'c : B.card ≤ 2 * B'.card := by have := card_sdiff_add_card_eq_card hsub; dsimp [B']; omega
    have hsB : B' ⊆ S := sdiff_subset.trans hB
    rw [pow_succ, mul_comm (2 ^ t)]
    obtain ⟨Z, hZ, T, hT, hz, ht', hZT⟩ := ih B' (inh B' hsB) (by omega) (!b)
    have hcross x (hx' : x ∈ X) y (hy' : y ∈ Z) : Fits G (!b) x y := by
      obtain ⟨hyB, hyb⟩ := mem_sdiff.1 (hZ hy')
      have hnb : ¬ Fits G b x y := fun h => hyb (mem_biUnion.2 ⟨x, hx', mem_filter.2 ⟨hyB, h⟩⟩)
      cases b <;> simp_all [Fits]
    have hXZ : Hom G (!b) (X ∪ Z) := fun x hx' y hy' hxy => by
      rcases mem_union.1 hx' with hx' | hx' <;> rcases mem_union.1 hy' with hy' | hy'
      · exact hx hx' hy' hxy
      · exact hcross x hx' y hy'
      · have := hcross y hy' x hx'; cases b <;> simpa [Fits, adj_comm] using this
      · exact hz hx' hy' hxy
    have hc : (X ∪ Z).card = X.card + Z.card := card_union_of_disjoint (hAB.mono hX (hZ.trans sdiff_subset))
    have hs : X ∪ Z ⊆ S := union_subset (hX.trans hA) (hZ.trans hsB)
    obtain hle | hle := le_total Y.card T.card
    · exact orient (b := !b) ⟨X ∪ Z, hs, T, hT.trans hsB, hXZ, ht', by rw [hc, add_mul, two_mul]; exact Nat.add_le_add (hXY.trans (Nat.mul_le_mul_left _ hle)) hZT⟩
    · exact orient (b := !b) ⟨X ∪ Z, hs, Y, hY.trans hA, hXZ, hy, by rw [hc, add_mul, two_mul]; exact Nat.add_le_add hXY (hZT.trans (Nat.mul_le_mul_left _ hle))⟩

end

end OMA.E61

open Finset Filter SimpleGraph OMA.E61 in
theorem OMA.solution : type_of% @Erdos61.erdos_61.variants.erha89 := fun {α} _ _ H => by
  classical
  let l := Fintype.card α; let e := Fintype.equivFin α
  let fac : ℝ := 2 * (l + 2) * Real.log 2
  let rt : ℝ := Real.log 2 / (6 * (Real.sqrt fac + 1))
  have hfac : 0 < fac := by positivity
  have hrt : 0 < rt := by positivity
  refine ⟨rt, hrt, ?_⟩
  filter_upwards [eventually_ge_atTop (thr l 1)] with n hn
  intro G hfree
  have hE : ∃ i, n < thr l (i + 2) := ⟨n, n.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by omega) ((show n ≤ (n + 2 + 1) ^ 2 by nlinarith).trans (Nat.le_mul_of_pos_left _ (by positivity))))⟩
  let i := Nat.find hE; let t := i + 1
  have ht : 1 ≤ t := by omega
  have ht2 : n < thr l (t + 1) := Nat.find_spec hE
  have ht1 : thr l t ≤ n := by
    by_cases h0 : i = 0
    · simpa [t, h0] using hn
    · have := Nat.find_min hE (show i - 1 < i by omega); rw [show i - 1 + 2 = t by omega] at this; exact le_of_not_gt this
  have hn' : 0 < n := (pow_pos (by decide) _).trans_le hn
  have hf : ¬∃ f : Fin l ↪ Fin n, (∀ i, f i ∈ univ) ∧ H.comap e.symm = G.comap f := fun ⟨f, _, h⟩ =>
    hfree ⟨e.toEmbedding.trans f, by ext x y; simpa [SimpleGraph.comap_adj] using iff_of_eq (congrArg (fun A : SimpleGraph (Fin l) => A.Adj (e x) (e y)) h)⟩
  obtain ⟨A, _, B, _, hA, hB, hprod⟩ := witnesses G (H.comap e.symm) t univ hf (by simpa using ht1) true
  have hcl : G.IsClique A := fun _ hx _ hy hxy => by simpa [Fits] using hA hx hy hxy
  have hind : G.IsIndepSet B := fun _ hx _ hy hxy => by simpa [Fits] using hB hx hy hxy
  by_contra! hc
  have hAl : (A.card : ℝ) < Real.exp (rt * Real.sqrt (Real.log n)) := (Nat.cast_le.2 hcl.card_le_cliqueNum).trans_lt hc.2
  have hBl : (B.card : ℝ) < Real.exp (rt * Real.sqrt (Real.log n)) := (Nat.cast_le.2 hind.card_le_indepNum).trans_lt hc.1
  have hpr : (2 : ℝ) ^ t ≤ (A.card : ℝ) * B.card := by exact_mod_cast hprod
  have hl : Real.log (n : ℝ) ≤ fac * ((t : ℝ) + 2) ^ 2 := by
    have hh := Real.log_le_log (by exact_mod_cast hn') (by exact_mod_cast ht2.le : (n : ℝ) ≤ (thr l (t + 1) : ℕ))
    simp only [thr, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hh
    dsimp [fac]; linarith only [hh]
  have hs : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt fac * ((t : ℝ) + 2) :=
    (Real.sqrt_le_sqrt hl).trans_eq (by rw [Real.sqrt_mul hfac.le, Real.sqrt_sq (by positivity)])
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hs' : Real.sqrt (Real.log (n : ℝ)) ≤ 3 * (t : ℝ) * (Real.sqrt fac + 1) :=
    hs.trans ((mul_le_mul_of_nonneg_left (by linarith : (t : ℝ) + 2 ≤ 3 * t) (Real.sqrt_nonneg _)).trans (by nlinarith [Real.sqrt_nonneg fac]))
  have hkey : rt * Real.sqrt (Real.log (n : ℝ)) ≤ (t : ℝ) * Real.log 2 / 2 :=
    (mul_le_mul_of_nonneg_left hs' hrt.le).trans_eq (by
      have : Real.sqrt fac + 1 ≠ 0 := by linarith [Real.sqrt_nonneg fac]
      dsimp [rt]; field_simp; norm_num)
  have he : Real.exp (rt * Real.sqrt (Real.log n)) ^ 2 ≤ (2 : ℝ) ^ t := by
    rw [pow_two, ← Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.2 (by linarith)
  have hc' := mul_lt_mul'' hAl hBl (by positivity : (0 : ℝ) ≤ A.card) (by positivity : (0 : ℝ) ≤ B.card)
  rw [← pow_two] at hc'
  exact hc'.not_ge (he.trans hpr)
