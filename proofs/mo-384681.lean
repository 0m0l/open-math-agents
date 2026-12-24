import OMAStatements.S_mo_384681
import Mathlib

/- The full bit-vector baseline, the hold-on-rejection TV formula and
a rank-two partition sampler were noted by @ihor-sokoliuk on the
Left to Solve desk, note #740542, 30 November 2026.
See https://lefttosolve.com/p/mo-384681.
We use a canonical row code on (r−1)-sets to shrink the proposal space. -/

namespace OMA.S_mo_384681

noncomputable section
open Finset
open scoped Classical

theorem valid_iff {n r : ℕ} {B : Family n} :
    Valid r B ↔ ∃! M : Matroid (Fin n), M.E = Set.univ ∧ M.eRank = r ∧
      ∀ b : Finset (Fin n), M.IsBase (b : Set (Fin n)) ↔ b ∈ B := by
  constructor
  · intro h
    let P (X : Set (Fin n)) := ∃ b ∈ B, (b : Set (Fin n)) = X
    obtain ⟨b, hb⟩ := h.1
    have hex : Matroid.ExchangeProperty P := by
      rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ x hx
      obtain ⟨y, hy, he⟩ := h.2.2 u hu v hv x (mem_sdiff.mpr hx)
      exact ⟨y, mem_sdiff.mp hy, _, he, by rw [coe_insert, coe_erase]⟩
    let M := Matroid.ofIsBaseOfFinite (Set.finite_univ (α := Fin n)) P
      ⟨_, b, hb, rfl⟩ hex (fun _ _ => Set.subset_univ _)
    have hB (u : Finset (Fin n)) : M.IsBase (u : Set (Fin n)) ↔ u ∈ B := by
      change P (u : Set (Fin n)) ↔ u ∈ B
      simp [P]
    refine ⟨M, ⟨rfl, ?_, hB⟩, ?_⟩
    · rw [← ((hB b).mpr hb).encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard, h.2.1 b hb]
    · intro N hN
      apply Matroid.ext_isBase hN.1
      intro X _
      simpa only [Set.coe_toFinset] using (hN.2.2 X.toFinset).trans (hB X.toFinset).symm
  · rintro ⟨M, ⟨_, hr, hB⟩, _⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨X, hX⟩ := M.exists_isBase
      exact ⟨X.toFinset, (hB _).mp (by simpa only [Set.coe_toFinset])⟩
    · intro b hb
      have hc := ((hB b).mpr hb).encard_eq_eRank.trans hr
      rw [Set.encard_coe_eq_coe_finsetCard] at hc
      exact_mod_cast hc
    · intro b hb c hc x hx
      obtain ⟨y, hy, he⟩ := ((hB b).mpr hb).exchange ((hB c).mpr hc)
        (e := x) (mem_sdiff.mp hx)
      refine ⟨y, mem_sdiff.mpr hy, (hB _).mp ?_⟩
      rwa [coe_insert, coe_erase]

theorem edge_iff {n r : ℕ} {B : Family n} (h : Valid r B) {A : Finset (Fin n)}
    (ha : A.card + 2 = r) {x y : Fin n} :
    insert y (insert x A) ∈ B ↔
      (row B A x).Nonempty ∧ (row B A y).Nonempty ∧ row B A x ≠ row B A y := by
  have fresh {u v : Fin n} (he : insert v (insert u A) ∈ B) : v ∉ insert u A := by
    intro hv
    rw [insert_eq_of_mem hv] at he
    have hc := h.2.1 _ he
    have hl := card_insert_le u A
    omega
  have sub {u v : Fin n} (hv : (row B A v).Nonempty)
      (hn : insert u (insert v A) ∉ B) : row B A u ⊆ row B A v := by
    intro z hz
    obtain ⟨w, hw⟩ := hv
    by_cases hwz : w = z
    · exact hwz ▸ hw
    have hb := (mem_filter.mp hw).2
    have hc := (mem_filter.mp hz).2
    have hfw := fresh hb
    have hout : w ∉ insert z (insert u A) := by
      simp only [mem_insert, not_or]
      refine ⟨hwz, ?_, fun ha => hfw (mem_insert_of_mem ha)⟩
      intro he
      exact hn (he ▸ hb)
    obtain ⟨j, hj, he⟩ := h.2.2 _ hb _ hc w
      (mem_sdiff.mpr ⟨mem_insert_self _ _, hout⟩)
    rw [erase_insert hfw] at he
    obtain ⟨hj, hn'⟩ := mem_sdiff.mp hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_filter.mpr ⟨mem_univ _, he⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact False.elim (hn he)
    exact False.elim (hn' (mem_insert_of_mem (mem_insert_of_mem hj)))
  have swap : insert x (insert y A) = insert y (insert x A) := insert_comm _ _ _
  constructor
  · intro he
    have hxy : y ∈ row B A x := mem_filter.mpr ⟨mem_univ _, he⟩
    refine ⟨⟨y, hxy⟩, ⟨x, mem_filter.mpr ⟨mem_univ _, by rwa [swap]⟩⟩, ?_⟩
    intro heq
    rw [heq] at hxy
    exact fresh (mem_filter.mp hxy).2 (mem_insert_self _ _)
  · rintro ⟨hx, hy, hne⟩
    by_contra hn
    exact hne (Subset.antisymm (sub hy (by rwa [swap])) (sub hx hn))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos636.erdos_636.variants.erdos_faudree_sos.lean#L151-L153 (via LTS Wiki)
theorem volume_eq (n r : ℕ) : Fintype.card (Word n r) = volume n r := by
  match r with
  | 0 =>
    change Fintype.card Unit = 1
    simp
  | 1 =>
    change Fintype.card (Fin n → Bool) = 2^n
    simp
  | k+2 =>
    change Fintype.card (Slot n k → Option (Fin n)) = (n+1)^(n.choose (k+1))
    simp [Slot]

theorem inhabited_state {n r : ℕ} (hr : r ≤ n) : Nonempty (State n r) := by
  have h : (powersetCard r (univ : Finset (Fin n))).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using hr)
  obtain ⟨b, hb⟩ := h
  have hc := (mem_powersetCard.mp hb).2
  refine ⟨⟨{b}, singleton_nonempty b, ?_, ?_⟩⟩
  · simpa using hc
  · intro u hu v hv x hx
    have hu' := mem_singleton.mp hu
    have hv' := mem_singleton.mp hv
    simp [hu', hv'] at hx

section

variable {n k : ℕ} {B : Family n} {A : Finset (Fin n)} {x y : Fin n}

lemma label_live : label B A x ≠ none ↔ (row B A x).Nonempty := by
  unfold label
  split <;> simp_all

lemma label_same (hx : (row B A x).Nonempty) (hy : (row B A y).Nonempty) :
    label B A x = label B A y ↔ row B A x = row B A y := by
  let C (z : Fin n) := univ.filter fun i => row B A i = row B A z
  have hc (z : Fin n) : (C z).Nonempty := ⟨z, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hrep (z : Fin n) : row B A ((C z).min' (hc z)) = row B A z :=
    (mem_filter.mp (min'_mem (C z) (hc z))).2
  unfold label
  rw [if_pos hx, if_pos hy, Option.some.injEq]
  change (C x).min' (hc x) = (C y).min' (hc y) ↔ _
  constructor
  · intro he
    exact (hrep x).symm.trans ((congrArg (row B A) he).trans (hrep y))
  · intro he
    have heq : C x = C y := by simp only [C, he]
    exact le_antisymm
      (min'_le _ _ (heq.symm ▸ min'_mem (C y) (hc y)))
      (min'_le _ _ (heq ▸ min'_mem (C x) (hc x)))

lemma read_pair (h : Valid (k+2) B) (ha : A.card = k) :
    insert y (insert x A) ∈ B ↔
      label B A x ≠ none ∧ label B A y ≠ none ∧ label B A x ≠ label B A y := by
  rw [edge_iff h (congrArg (· + 2) ha), label_live, label_live]
  exact and_congr_right fun hx => and_congr_right fun hy => not_congr (label_same hx hy).symm

lemma write_insert (B : Family n) (s : Slot n k)
    (hs : s.val = insert x A) (hx : ∀ a ∈ A, a < x) :
    writeSlot B s = label B A x := by
  have hm : x ∈ s.val := hs.symm ▸ mem_insert_self _ _
  have hmax : s.val.max' ⟨x, hm⟩ = x := by
    refine (max'_eq_iff _ _ _).mpr ⟨hm, fun a ha => ?_⟩
    rw [hs] at ha
    rcases mem_insert.mp ha with rfl | ha
    · exact le_rfl
    · exact (hx _ ha).le
  have hnot : x ∉ A := fun h => lt_irrefl _ (hx _ h)
  unfold writeSlot
  dsimp only
  rw [dif_pos ⟨x, hm⟩, hmax, hs, erase_insert hnot]

lemma peel (b : Finset (Fin n)) (hb : b.card = k + 2) :
    ∃ (A : Finset (Fin n)) (x y : Fin n),
      A.card = k ∧ (∀ a ∈ A, a < x) ∧ x < y ∧ b = insert y (insert x A) := by
  have hb' : b.Nonempty := card_pos.mp (by omega)
  let y := b.max' hb'
  let u := b.erase y
  have hy : y ∈ b := b.max'_mem hb'
  have hu : u.card = k + 1 := by
    rw [show u = b.erase y from rfl, card_erase_of_mem hy, hb]
    omega
  have hu' : u.Nonempty := card_pos.mp (by omega)
  let x := u.max' hu'
  have hx : x ∈ u := u.max'_mem hu'
  refine ⟨u.erase x, x, y, ?_, fun a ha => u.lt_max'_of_mem_erase_max' hu' ha,
    b.lt_max'_of_mem_erase_max' hb' hx, ?_⟩
  · rw [card_erase_of_mem hx, hu, Nat.add_sub_cancel]
  · rw [insert_erase hx]
    exact (insert_erase hy).symm

lemma slot_exists (ha : A.card = k) (hx : ∀ a ∈ A, a < x) :
    ∃ s : Slot n k, s.val = insert x A := by
  refine ⟨⟨insert x A, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩⟩, rfl⟩
  rw [card_insert_of_notMem (fun h => lt_irrefl _ (hx _ h)), ha]

lemma read_high (h : Valid (k+2) B) :
    readWord n (k+2) (encode B (k+2)) = B := by
  ext b
  change b ∈ (powersetCard (k+2) univ).filter (passes (writeSlot B)) ↔ b ∈ B
  constructor
  · intro hb
    obtain ⟨A,x,y,s,t,ha,hx,hxy,he,hs,ht,hl⟩ := (mem_filter.mp hb).2
    rw [he, read_pair h ha]
    rw [write_insert B s hs hx, write_insert B t ht (fun a ha => (hx a ha).trans hxy)] at hl
    exact hl
  · intro hb
    have hb' := h.2.1 _ hb
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hb'⟩, ?_⟩
    obtain ⟨A,x,y,ha,hx,hxy,he⟩ := peel b hb'
    have hy : ∀ a ∈ A, a < y := fun a ha => (hx a ha).trans hxy
    obtain ⟨s,hs⟩ := slot_exists ha hx
    obtain ⟨t,ht⟩ := slot_exists ha hy
    refine ⟨A,x,y,s,t,ha,hx,hxy,he,hs,ht,?_⟩
    rw [write_insert B s hs hx, write_insert B t ht hy, ← read_pair h ha, ← he]
    exact hb

theorem read_encode {r : ℕ} (h : Valid r B) : readWord n r (encode B r) = B := by
  match r with
  | 0 =>
    change ({∅} : Family n) = B
    have empty : ∀ b ∈ B, b = ∅ := fun b hb => card_eq_zero.mp (h.2.1 b hb)
    ext b
    rw [mem_singleton]
    refine ⟨?_, empty b⟩
    obtain ⟨a,ha⟩ := h.1
    intro he
    rwa [he, ← empty a ha]
  | 1 =>
    ext b
    simp only [readWord, encode, mem_image, mem_filter, mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hb
      obtain ⟨i, rfl⟩ := card_eq_one.mp (h.2.1 _ hb)
      exact ⟨i, hb, rfl⟩
  | _+2 => exact read_high h

theorem unique_word {r : ℕ} (X : State n r) : ∃! w : Word n r, decode n r w = some X := by
  refine ⟨encode X.val r, ?_, ?_⟩
  · unfold decode
    simp only [read_encode X.property, X.property, and_self, dite_true]
  · intro w hw
    unfold decode at hw
    dsimp only at hw
    split at hw
    · rename_i h
      have ht : readWord n r w = X.val := congrArg Subtype.val (Option.some.inj hw)
      exact (congrArg (fun b => encode b r) ht.symm).trans h.2 |>.symm
    · contradiction

end

section Sampling
variable {X Y : Type} [Fintype X] [Fintype Y]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a108393.R1.H2.R1.lean#L154-L157 (via LTS Wiki)
private theorem finiteProb_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    finiteProb P = (∑ z, if P z then (1:ℝ) else 0) / Fintype.card α := by
  rw [← Finset.sum_filter]
  simp [finiteProb]
  congr 3
  ext a
  simp

private theorem decoder_sum (D : Y → Option X) (hc : ∀ x, ∃! z, D z = some x)
    (g : Option X → ℝ) :
    ∑ z, g (D z) = ∑ x, g (some x) +
      ((Fintype.card Y : ℝ) - Fintype.card X) * g none := by
  have h (z : Y) : g (D z) = g none +
      ∑ x, if D z = some x then g (some x) - g none else 0 := by
    cases D z with
    | none => simp
    | some x => simp
  have hsum (x : X) :
      (∑ z, if D z = some x then g (some x) - g none else 0) = g (some x) - g none := by
    obtain ⟨u, hu, huniq⟩ := hc x
    have he (z : Y) : D z = some x ↔ z = u := ⟨huniq z, fun h' => h'.symm ▸ hu⟩
    simp [he]
  simp_rw [h]
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ) (f := fun (z : Y) (x : X) =>
    if D z = some x then g (some x) - g none else 0)]
  simp_rw [hsum]
  rw [sum_sub_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.lean#L501-L545 (via LTS Wiki)
private theorem sample_succ [Nonempty Y] (D : Y → Option X) (hc : ∀ x, ∃! z, D z = some x)
    (x : X) (t : ℕ) (s : Finset X) :
    sampleProb D x (t+1) s =
      (s.card : ℝ) / Fintype.card Y +
      (1 - (Fintype.card X : ℝ) / Fintype.card Y) * sampleProb D x t s := by
  let δ (u : X) := if u ∈ s then (1:ℝ) else 0
  let g (o : Option X) := ∑ v : Fin t → Y, δ (o.getD (sampleTape D x t v))
  let e := Fin.consEquiv (fun _ : Fin (t+1) => Y)
  have hcard : Fintype.card (Fin (t+1) → Y) =
      Fintype.card Y * Fintype.card (Fin t → Y) := by
    rw [← Fintype.card_congr e, Fintype.card_prod]
  have hcount : (∑ v, if sampleTape D x (t+1) v ∈ s then (1:ℝ) else 0) =
      ∑ z, g (D z) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => sum_congr rfl fun v _ => ?_
    have he : e (z, v) = Fin.cons z v := rfl
    rw [he, sampleTape, Fin.cons_zero, Fin.tail_cons]
  have hsum : (∑ y, g (some y)) = Fintype.card (Fin t → Y) * (s.card:ℝ) := by
    simp only [g, Option.getD_some, sum_const, card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    unfold δ
    rw [← Finset.sum_filter]
    simp
  have hprob : sampleProb D x t s = g none / Fintype.card (Fin t → Y) := by
    rw [sampleProb, finiteProb_sum]
    rfl
  rw [hprob, sampleProb, finiteProb_sum, hcount, decoder_sum D hc, hsum, hcard, Nat.cast_mul]
  have hy : (0:ℝ) < Fintype.card Y := by positivity
  have ht : (0:ℝ) < Fintype.card (Fin t → Y) := by positivity
  field_simp

private theorem point_gap (x : X) (s : Finset X) :
    |(if x ∈ s then (1:ℝ) else 0) - (s.card:ℝ) / Fintype.card X| ≤
      1 - 1 / (Fintype.card X:ℝ) := by
  let _ : Nonempty X := ⟨x⟩
  have hp : (0:ℝ) < Fintype.card X := by positivity
  by_cases h : x ∈ s
  · have h₁ : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr ⟨x, h⟩
    have h₂ : (s.card:ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ s
    have h₃ : (s.card:ℝ) / Fintype.card X ≤ 1 := (div_le_one hp).mpr h₂
    rw [if_pos h, abs_of_nonneg (sub_nonneg.mpr h₃)]
    exact sub_le_sub_left (div_le_div_of_nonneg_right h₁ hp.le) _
  · have h₁ : (s.card:ℝ) + 1 ≤ Fintype.card X := by
      exact_mod_cast Nat.succ_le_iff.mpr (card_lt_univ_of_notMem h)
    rw [if_neg h, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    rw [le_sub_iff_add_le, ← add_div, div_le_one hp]
    exact h₁

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.lean#L453-L467 (via LTS Wiki)
theorem mixing (D : Y → Option X) (hc : ∀ x, ∃! z, D z = some x) : Mixing D := by
  intro x
  let _ : Nonempty X := ⟨x⟩
  obtain ⟨z, -, -⟩ := hc x
  let _ : Nonempty Y := ⟨z⟩
  have hx : (0:ℝ) < Fintype.card X := by positivity
  have hy : (0:ℝ) < Fintype.card Y := by positivity
  let q := 1 - (Fintype.card X : ℝ) / Fintype.card Y
  have hq : finiteProb (fun z => D z = none) = q := by
    rw [finiteProb_sum, decoder_sum D hc (fun o => if o = none then 1 else 0)]
    simp [q, sub_div, hy.ne']
  have hq0 : 0 ≤ q := hq ▸ (show 0 ≤ finiteProb (fun z => D z = none) by
    unfold finiteProb
    positivity)
  refine ⟨hq, hq0, sub_lt_self _ (div_pos hx hy), ?_⟩
  intro t
  have law (s : Finset X) : sampleProb D x t s =
      (1 - q^t) * ((s.card:ℝ) / Fintype.card X) + q^t * (if x ∈ s then 1 else 0) := by
    induction t with
    | zero => simp [sampleProb, finiteProb_sum, sampleTape]
    | succ t ih =>
      have hscalar : (s.card : ℝ) / Fintype.card Y =
          (1 - q) * ((s.card:ℝ) / Fintype.card X) := by
        dsimp [q]
        field_simp
        ring
      rw [sample_succ D hc, ih, hscalar, pow_succ]
      dsimp [q]
      ring
  have gap (s : Finset X) : |sampleProb D x t s - (s.card:ℝ) / Fintype.card X| =
      q^t * |(if x ∈ s then (1:ℝ) else 0) - (s.card:ℝ) / Fintype.card X| := by
    rw [law, show (1 - q^t) * ((s.card:ℝ) / Fintype.card X) +
        q^t * (if x ∈ s then 1 else 0) - (s.card:ℝ) / Fintype.card X =
        q^t * ((if x ∈ s then (1:ℝ) else 0) - (s.card:ℝ) / Fintype.card X) by ring,
      abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  refine ⟨law, ⟨{x}, ?_⟩, ?_⟩
  · have hle : 1 / (Fintype.card X:ℝ) ≤ 1 := (div_le_one hx).mpr (by
      exact_mod_cast Fintype.card_pos (α := X))
    simpa only [mem_singleton_self, if_true, card_singleton, Nat.cast_one,
      abs_of_nonneg (sub_nonneg.mpr hle)] using gap {x}
  · rintro _ ⟨s, rfl⟩
    dsimp only
    rw [gap]
    exact mul_le_mul_of_nonneg_left (point_gap x s) (pow_nonneg hq0 _)

end Sampling

end
end OMA.S_mo_384681

open OMA.S_mo_384681

theorem OMA.solution : type_of% @OMA.S_mo_384681.main := by
  classical
  intro n r hr
  exact ⟨fun _ => valid_iff, inhabited_state hr, volume_eq n r, fun B => read_encode B.property,
    unique_word, mixing _ unique_word⟩
