import OMAStatements.S_mo_499442

namespace OMA.P_mo_499442

open MeasureTheory Computability Encodable
open scoped ENNReal

section CylinderHelpers

private lemma measurableSet_cantorCyl (w : List Bool) :
    MeasurableSet (OMA.S_mo_499442.cantorCyl w) := by
  have h : OMA.S_mo_499442.cantorCyl w =
      ⋂ i : Fin w.length, {x : ℕ → Bool | x i.1 = w[i.1]} := by
    ext x
    simp [OMA.S_mo_499442.cantorCyl]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  exact MeasurableSet.preimage (MeasurableSet.singleton w[i.1]) (measurable_pi_apply i.1)

private lemma measurableSet_baireCyl (w : List ℕ) :
    MeasurableSet (OMA.S_mo_499442.baireCyl w) := by
  have h : OMA.S_mo_499442.baireCyl w =
      ⋂ i : Fin w.length, {x : ℕ → ℕ | x i.1 = w[i.1]} := by
    ext x
    simp [OMA.S_mo_499442.baireCyl]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  exact MeasurableSet.preimage (MeasurableSet.singleton w[i.1]) (measurable_pi_apply i.1)

private lemma measurableSet_enumOpen {α β : Type*} [MeasurableSpace α]
    (cyl : List β → Set α) (hcyl : ∀ w, MeasurableSet (cyl w))
    (e : ℕ × ℕ → Option (List β)) (n : ℕ) :
    MeasurableSet (OMA.S_mo_499442.enumOpen cyl e n) := by
  refine MeasurableSet.iUnion fun k => ?_
  cases e (n, k) with
  | none => simp
  | some w => exact hcyl w

private lemma atom_ml_random {α β : Type*} [MeasurableSpace α] [Primcodable β]
    (cyl : List β → Set α) (O : Set (ℕ →. ℕ)) (μ : Measure α) (x : α)
    (hx : 0 < μ {x}) :
    OMA.S_mo_499442.IsMLRandom cyl O μ x := by
  intro U hU hxU
  rcases hU with ⟨_, _, _, hmeas⟩
  have hlt : ∃ n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n < μ {x} := by
    by_cases htop : μ {x} = ⊤
    · exact ⟨0, by simp [htop]⟩
    · have hzero : Filter.Tendsto (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ n) Filter.atTop (nhds 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      exact (hzero.eventually (eventually_lt_nhds hx)).exists
  rcases hlt with ⟨n, hn⟩
  have hxUn : x ∈ U n := Set.mem_iInter.mp hxU n
  have hle : μ {x} ≤ μ (U n) := measure_mono (Set.singleton_subset_iff.mpr hxUn)
  exact not_lt_of_ge (hle.trans (hmeas n)) hn

end CylinderHelpers

section ComputabilityHelpers

private lemma nat_recursiveIn_of_eq {O : Set (ℕ →. ℕ)} {f g : ℕ →. ℕ}
    (hf : Nat.RecursiveIn O f) (H : ∀ n, f n = g n) : Nat.RecursiveIn O g :=
  Nat.RecursiveIn.of_eq hf H

private lemma computableIn_of_eq {α σ : Type*} [Primcodable α] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f g : α → σ} (hf : ComputableIn O f) (H : ∀ a, f a = g a) :
    ComputableIn O g := by
  have : f = g := funext H
  rwa [← this]

private lemma computableIn_comp {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {O : Set (ℕ →. ℕ)} {g : β → γ} {f : α → β}
    (hg : ComputableIn O g) (hf : ComputableIn O f) :
    ComputableIn O (fun a => g (f a)) := by
  have hg' : Nat.RecursiveIn O (fun m => Part.bind (decode (α := β) m : Part β) fun b =>
      Part.some (encode (g b))) := by
    simpa [ComputableIn, RecursiveIn, Part.map_some] using hg
  have hf' : Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun a =>
      Part.some (encode (f a))) := by
    simpa [ComputableIn, RecursiveIn, Part.map_some] using hf
  have hcomp := Nat.RecursiveIn.comp hg' hf'
  change Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun a =>
      (Part.some (g (f a))).map encode)
  refine nat_recursiveIn_of_eq hcomp (fun n => ?_)
  cases decode (α := α) n with
  | none => simp
  | some a => simp [encodek]

private lemma computableIn_of_option {α σ : Type*} [Primcodable α] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : ℕ → Option α} (hf : Computable f)
    {g : α → σ} (hg : ComputableIn O g) :
    Nat.RecursiveIn O (fun n => Part.bind (f n : Part α) fun a => Part.some (encode (g a))) := by
  have hf' : Nat.RecursiveIn O (fun n => Part.bind (f n : Part α) fun a => Part.some (encode a)) := by
    have hp : Nat.Partrec (fun n => Part.bind (f n : Part α) fun a => Part.some (encode a)) := by
      have hp1 : Partrec (fun n : ℕ => (f n : Part α)) := Computable.ofOption hf
      have hp2 : Partrec (fun n : ℕ => (f n : Part α).map encode) :=
        Partrec.map_encode_iff.mpr hp1
      exact Partrec.nat_iff.mp (Partrec.of_eq hp2 (fun n => by cases f n <;> simp))
    exact Nat.Partrec.recursiveIn hp
  have hg' : Nat.RecursiveIn O (fun m => Part.bind (decode (α := α) m : Part α) fun a =>
      Part.some (encode (g a))) := by
    simpa [ComputableIn, RecursiveIn, Part.map_some] using hg
  have hcomp := Nat.RecursiveIn.comp hg' hf'
  refine nat_recursiveIn_of_eq hcomp (fun n => ?_)
  cases f n with
  | none => simp
  | some a => simp [encodek]

private lemma computableIn_pair {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {O : Set (ℕ →. ℕ)} {f : α → β} {g : α → γ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => (f a, g a)) := by
  have hf' : Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun a =>
      Part.some (encode (f a))) := by
    simpa [ComputableIn, RecursiveIn, Part.map_some] using hf
  have hg' : Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun a =>
      Part.some (encode (g a))) := by
    simpa [ComputableIn, RecursiveIn, Part.map_some] using hg
  have hpair := Nat.RecursiveIn.pair hf' hg'
  change Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun a =>
      (Part.some (f a, g a)).map encode)
  refine nat_recursiveIn_of_eq hpair (fun n => ?_)
  cases decode (α := α) n with
  | none => simp [seq_eq_bind_map]
  | some a => simp [seq_eq_bind_map, Part.map_some]

private lemma computableIn_of_oracle_apply {α : Type*} [Primcodable α]
    {O : Set (ℕ →. ℕ)} {g : ℕ →. ℕ} (hg : g ∈ O)
    {h : α → ℕ} (hh : Computable h) {t : α → ℕ}
    (ht : ∀ a, t a ∈ g (h a)) :
    ComputableIn O t := by
  have hh' : ComputableIn O h := hh.computableIn
  have hh_nat : Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun a =>
      Part.some (encode (h a))) := by
    simpa [ComputableIn, RecursiveIn, Part.map_some] using hh'
  have hcomp := Nat.RecursiveIn.comp (Nat.RecursiveIn.oracle g hg) hh_nat
  change Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun a =>
      (Part.some (t a)).map encode)
  refine nat_recursiveIn_of_eq hcomp (fun n => ?_)
  cases decode (α := α) n with
  | none =>
    erw [Part.coe_none]
    ext y
    constructor
    · rintro ⟨⟨⟨h0, _⟩, _⟩, _⟩; exact False.elim h0
    · intro hy; simp at hy
  | some a =>
    simp only [Part.coe_some, Part.bind_some, Part.map_some, encode_nat]
    have hga : g (h a) = Part.some (t a) := Part.eq_some_iff.mpr (ht a)
    ext y; simp [Bind.bind, Part.bind, hga]

private lemma computableIn_nat_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : α → ℕ} {g : α → σ} {h : α × ℕ × σ → σ}
    (hf : ComputableIn O f) (hg : ComputableIn O g)
    (hh : ComputableIn O h) :
    ComputableIn O (fun a => Nat.rec (motive := fun _ => σ) (g a) (fun n IH => h (a, n, IH)) (f a)) := by
  have hg_nat : Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun a =>
      Part.some (encode (g a))) := by
    simpa [ComputableIn, RecursiveIn, Part.map_some] using hg
  let dec3 : ℕ → Option (α × ℕ × σ) := fun p =>
    (decode (α := α) (Nat.unpair p).1).bind fun a =>
      (decode (α := σ) (Nat.unpair (Nat.unpair p).2).2).map fun s =>
        (a, (Nat.unpair (Nat.unpair p).2).1, s)
  have hdec3 : Computable dec3 := by
    refine Computable.of_eq (Computable.decode (α := α × ℕ × σ)) (fun p => ?_)
    simp [dec3, decode_prod_val]
    rfl
  have hh_nat := computableIn_of_option hdec3 hh
  have hprec := Nat.RecursiveIn.prec hg_nat hh_nat
  have hpair_nat : Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun a =>
      Part.some (Nat.pair n (f a))) := by
    have h1 : Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun _ =>
        Part.some n) := by
      have hp : Nat.Partrec (fun n => Part.bind (decode (α := α) n : Part α) fun _ => Part.some n) := by
        have hc : Computable (fun n : ℕ => (decode (α := α) n).map (fun _ => n)) :=
          Computable.option_map (Computable.decode (α := α)) (Computable.to₂ (α := ℕ) (β := α) Computable.fst)
        have hpart := Computable.ofOption hc
        exact Partrec.nat_iff.mp (Partrec.of_eq hpart (fun n => by cases decode (α := α) n <;> simp))
      exact Nat.Partrec.recursiveIn hp
    have h2 : Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun a =>
        Part.some (f a)) := by
      simpa [ComputableIn, RecursiveIn, Part.map_some, encode_nat] using hf
    have hp := Nat.RecursiveIn.pair h1 h2
    refine nat_recursiveIn_of_eq hp (fun n => ?_)
    cases decode (α := α) n with
    | none => simp [seq_eq_bind_map]
    | some a => simp [seq_eq_bind_map]
  have hcomp := Nat.RecursiveIn.comp hprec hpair_nat
  change Nat.RecursiveIn O (fun n => Part.bind (decode (α := α) n : Part α) fun a =>
      (Part.some (Nat.rec (motive := fun _ => σ) (g a) (fun m IH => h (a, m, IH)) (f a))).map encode)
  refine nat_recursiveIn_of_eq hcomp (fun n => ?_)
  cases hn : decode (α := α) n with
  | none => simp
  | some a =>
    simp only [Part.map_some]
    suffices ∀ m, m.rec (Part.bind (decode (α := α) n : Part α) fun a => Part.some (encode (g a)))
        (fun y IH => do
          let i ← IH
          Part.bind (dec3 (Nat.pair n (Nat.pair y i)) : Part (α × ℕ × σ)) fun p =>
            Part.some (encode (h p))) =
        Part.some (encode (Nat.rec (motive := fun _ => σ) (g a) (fun m IH => h (a, m, IH)) m)) by
      simpa [Part.bind_some, Nat.unpair_pair] using this (f a)
    intro m
    induction m with
    | zero => simp [hn]
    | succ m ih =>
      change Part.bind _ (fun i => (dec3 (Nat.pair n (Nat.pair m i)) : Part (α × ℕ × σ)).bind fun p => Part.some (encode (h p))) = _
      rw [ih, Part.bind_some]
      simp [dec3, Nat.unpair_pair, hn, encodek]

private lemma computableIn_rfind {O : Set (ℕ →. ℕ)} {p : ℕ → ℕ → Bool}
    (hp : ComputableIn O (fun q : ℕ × ℕ => p q.1 q.2))
    {f : ℕ → ℕ} (hf : ∀ a, p a (f a) = true ∧ ∀ m < f a, p a m = false) :
    ComputableIn O f := by
  have h_eq : Nat.RecursiveIn O (fun n => Part.some (if p (Nat.unpair n).1 (Nat.unpair n).2 then 0 else 1)) := by
    have hunp : Computable (fun n : ℕ => Nat.unpair n) := Computable.unpair
    have hp' := computableIn_comp hp hunp.computableIn
    have hc : Computable (fun b : Bool => if b then 0 else 1) :=
      Computable.of_eq (Computable.cond Computable.id (Computable.const 0) (Computable.const 1))
        (fun b => by cases b <;> rfl)
    have hp'' := computableIn_comp hc.computableIn hp'
    refine nat_recursiveIn_of_eq (by simpa [ComputableIn, RecursiveIn, Part.map_some] using hp'') (fun n => ?_)
    simp
  have hrf := Nat.RecursiveIn.rfind h_eq
  refine RecursiveIn.iff_nat.mpr (Nat.RecursiveIn.of_eq_tot hrf (fun a => ?_))
  erw [Nat.mem_rfind]
  simp only [Nat.unpair_pair]
  refine ⟨by simp [(hf a).1], ?_⟩
  intro m hm
  simp [(hf a).2 m hm]


private lemma computableIn_to_turingReducible {O : ℕ →. ℕ} {f : ℕ → ℕ}
    (hf : ComputableIn {O} f) : TuringReducible (fun n => Part.some (f n)) O := by
  simpa [TuringReducible, ComputableIn, RecursiveIn, Part.map_some, encode_nat, decode_nat] using hf

private lemma computable_pow2 : Computable (fun k : ℕ => (2 : ℕ) ^ k) := by
  have hmul : Computable (fun p : ℕ × ℕ × ℕ => p.2.2 * 2) :=
    (Primrec.nat_mul.to_comp).comp (Computable.snd.comp Computable.snd) (Computable.const 2)
  have hrec := Computable.nat_rec Computable.id (Computable.const 1) (Computable.to₂ hmul)
  refine Computable.of_eq hrec (fun k => ?_)
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => simpa [pow_succ] using ih

end ComputabilityHelpers

section AtomComputability

private def prefixBool (x : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => prefixBool x n ++ [x n]

private lemma prefixBool_length (x : ℕ → Bool) (n : ℕ) : (prefixBool x n).length = n := by
  induction n with
  | zero => simp [prefixBool]
  | succ n ih => simp [prefixBool, ih]

private lemma prefixBool_get (x : ℕ → Bool) (n : ℕ) (i : Fin (prefixBool x n).length) :
    (prefixBool x n)[i.1] = x i.1 := by
  induction n with
  | zero =>
    simp [prefixBool] at i
    exact Fin.elim0 i
  | succ n ih =>
    have hi : i.1 < n + 1 := by simpa [prefixBool, prefixBool_length] using i.2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hi' : i.1 < (prefixBool x n).length := by simpa [prefixBool_length] using hlt
      simp [prefixBool, List.getElem_append_left hi', ih ⟨i.1, hi'⟩]
    · have hlen : (prefixBool x n).length = n := prefixBool_length x n
      simp [prefixBool, heq, hlen]

private lemma mem_cantorCyl_prefixBool (x : ℕ → Bool) (n : ℕ) :
    x ∈ OMA.S_mo_499442.cantorCyl (prefixBool x n) := by
  intro i
  rw [prefixBool_get x n i]

private lemma cantorCyl_prefixBool_antitone (x : ℕ → Bool) :
    Antitone (fun n => OMA.S_mo_499442.cantorCyl (prefixBool x n)) := by
  intro m n hmn y hy i
  have hi0 : i.1 < m := by simpa [prefixBool_length] using i.2
  have hi : i.1 < (prefixBool x n).length := by rw [prefixBool_length x n]; omega
  have hyi := hy ⟨i.1, hi⟩
  rw [prefixBool_get x n ⟨i.1, hi⟩] at hyi
  rw [prefixBool_get x m i]
  exact hyi

private lemma iInter_cantorCyl_prefixBool (x : ℕ → Bool) :
    (⋂ n : ℕ, OMA.S_mo_499442.cantorCyl (prefixBool x n)) = {x} := by
  ext y
  constructor
  · intro hy
    ext n
    have hyn := Set.mem_iInter.mp hy (n + 1)
    have hn : n < (prefixBool x (n + 1)).length := by rw [prefixBool_length]; omega
    have := hyn ⟨n, hn⟩
    rw [prefixBool_get x (n + 1) ⟨n, hn⟩] at this
    exact this
  · rintro rfl
    exact Set.mem_iInter.mpr (mem_cantorCyl_prefixBool _)

private lemma atom_computable_of_computable_prob
    (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (x : ℕ → Bool)
    (hcomp : OMA.S_mo_499442.IsComputableMeasure OMA.S_mo_499442.cantorCyl ∅ μ)
    (hx : 0 < μ {x}) : Computable x := by
  rcases hcomp with ⟨q, hq_comp, hq_approx⟩
  have hq : Computable q := by
    rw [ComputableIn] at hq_comp
    erw [recursiveIn_empty_iff] at hq_comp
    exact hq_comp
  have hμ_ne_top : μ {x} ≠ ⊤ := measure_ne_top μ {x}
  have hδ_pos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hx.ne' hμ_ne_top
  set δ : ℝ := (μ {x}).toReal
  have htend : Filter.Tendsto (fun n => μ (OMA.S_mo_499442.cantorCyl (prefixBool x n)))
      Filter.atTop (nhds (μ {x})) := by
    rw [← iInter_cantorCyl_prefixBool x]
    exact tendsto_measure_iInter_atTop
      (fun n => (measurableSet_cantorCyl _).nullMeasurableSet)
      (cantorCyl_prefixBool_antitone x)
      ⟨0, measure_ne_top μ _⟩
  have htend_real : Filter.Tendsto
      (fun n => (μ (OMA.S_mo_499442.cantorCyl (prefixBool x n))).toReal)
      Filter.atTop (nhds δ) :=
    (ENNReal.continuousAt_toReal hμ_ne_top).tendsto.comp htend
  have hN_ex : ∃ N : ℕ, (μ (OMA.S_mo_499442.cantorCyl (prefixBool x N))).toReal < δ + δ / 4 :=
    (htend_real.eventually (eventually_lt_nhds (by linarith))).exists
  rcases hN_ex with ⟨N, hN⟩
  have hK_ex : ∃ K : ℕ, (2⁻¹ : ℝ) ^ K < δ / 8 := by
    have h0 : Filter.Tendsto (fun k : ℕ => (2⁻¹ : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (h0.eventually (eventually_lt_nhds (by linarith))).exists
  rcases hK_ex with ⟨K, hK⟩
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hgap : 3 * δ / 8 * (2 : ℝ) ^ K + 1 < 7 * δ / 8 * (2 : ℝ) ^ K := by
    have hinv : (2⁻¹ : ℝ) ^ K = ((2 : ℝ) ^ K)⁻¹ := by rw [inv_pow]
    have h8 : 8 < δ * (2 : ℝ) ^ K := by
      have : ((2 : ℝ) ^ K)⁻¹ < δ / 8 := hinv ▸ hK
      have hmul := mul_lt_mul_of_pos_right this h2K_pos
      rw [inv_mul_cancel₀ h2K_pos.ne'] at hmul
      linarith
    linarith
  obtain ⟨M, hM_lo, hM_hi⟩ : ∃ M : ℕ, 3 * δ / 8 < (M : ℝ) / (2 : ℝ) ^ K ∧
      (M : ℝ) / (2 : ℝ) ^ K < 7 * δ / 8 := by
    refine ⟨Nat.floor (3 * δ / 8 * (2 : ℝ) ^ K) + 1, ?_, ?_⟩
    · rw [lt_div_iff₀ h2K_pos]
      push_cast
      exact Nat.lt_floor_add_one _
    · rw [div_lt_iff₀ h2K_pos]
      push_cast
      have hle : (Nat.floor (3 * δ / 8 * (2 : ℝ) ^ K) : ℝ) ≤ 3 * δ / 8 * (2 : ℝ) ^ K :=
        Nat.floor_le (by positivity)
      linarith
  set w₀ : List Bool := prefixBool x N
  have hspec : ∀ n ≥ N,
      x n = decide (M ≤ q (prefixBool x n ++ [true], K)) := by
    intro n hn
    have hsub_n : OMA.S_mo_499442.cantorCyl (prefixBool x n) ⊆
        OMA.S_mo_499442.cantorCyl w₀ := cantorCyl_prefixBool_antitone x hn
    have htrue_ge : δ ≤ (μ (OMA.S_mo_499442.cantorCyl (prefixBool x (n + 1)))).toReal := by
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)
      exact Set.singleton_subset_iff.mpr (mem_cantorCyl_prefixBool x (n + 1))
    have hfalse_le : ∀ b : Bool, b ≠ x n →
        (μ (OMA.S_mo_499442.cantorCyl (prefixBool x n ++ [b]))).toReal < δ / 4 := by
      intro b hb
      have hdisj : Disjoint (OMA.S_mo_499442.cantorCyl (prefixBool x n ++ [b])) ({x} : Set (ℕ → Bool)) := by
        rw [Set.disjoint_singleton_right]
        intro hxmem
        have hn_lt : n < (prefixBool x n ++ [b]).length := by simp [prefixBool_length]
        have := hxmem ⟨n, hn_lt⟩
        have hlen : (prefixBool x n).length = n := prefixBool_length x n
        simp [hlen] at this
        exact hb this.symm
      have hsub_b : OMA.S_mo_499442.cantorCyl (prefixBool x n ++ [b]) ⊆
          OMA.S_mo_499442.cantorCyl w₀ := by
        intro y hy
        apply hsub_n
        intro i
        have hi : i.1 < (prefixBool x n ++ [b]).length := by
          simp [prefixBool_length]
          have : i.1 < n := by simpa [prefixBool_length] using i.2
          omega
        have hyi := hy ⟨i.1, hi⟩
        have hi' : i.1 < (prefixBool x n).length := i.2
        simpa [List.getElem_append_left hi'] using hyi
      have hsub_diff : OMA.S_mo_499442.cantorCyl (prefixBool x n ++ [b]) ⊆
          OMA.S_mo_499442.cantorCyl w₀ \ {x} :=
        Set.subset_sdiff.mpr ⟨hsub_b, hdisj⟩
      have hdiff_meas : μ (OMA.S_mo_499442.cantorCyl w₀ \ {x}) =
          μ (OMA.S_mo_499442.cantorCyl w₀) - μ {x} :=
        measure_sdiff (Set.singleton_subset_iff.mpr (mem_cantorCyl_prefixBool x N))
          (MeasurableSet.singleton x).nullMeasurableSet hμ_ne_top
      have hle_diff : (μ (OMA.S_mo_499442.cantorCyl (prefixBool x n ++ [b]))).toReal ≤
          (μ (OMA.S_mo_499442.cantorCyl w₀)).toReal - δ := by
        have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_diff)
        rw [hdiff_meas, ENNReal.toReal_sub_of_le (measure_mono (Set.singleton_subset_iff.mpr (mem_cantorCyl_prefixBool x N))) (measure_ne_top μ _)] at h1
        exact h1
      linarith
    have happrox := hq_approx (prefixBool x n ++ [true]) K
    have happrox_le := (abs_le.mp happrox).1
    have happrox_ge := (abs_le.mp happrox).2
    cases hxn : x n
    · have hfl : (μ (OMA.S_mo_499442.cantorCyl (prefixBool x n ++ [true]))).toReal < δ / 4 :=
        hfalse_le true (by simp [hxn])
      have hq_lt : (q (prefixBool x n ++ [true], K) : ℝ) / (2 : ℝ) ^ K < (M : ℝ) / (2 : ℝ) ^ K := by
        linarith
      have hq_lt_nat : q (prefixBool x n ++ [true], K) < M := by
        have := (div_lt_div_iff_of_pos_right h2K_pos).mp hq_lt
        exact Nat.cast_lt.mp this
      simp [Nat.not_le.mpr hq_lt_nat]
    · have htr : δ ≤ (μ (OMA.S_mo_499442.cantorCyl (prefixBool x n ++ [true]))).toReal := by
        simpa [prefixBool, hxn] using htrue_ge
      have hq_gt : (M : ℝ) / (2 : ℝ) ^ K < (q (prefixBool x n ++ [true], K) : ℝ) / (2 : ℝ) ^ K := by
        linarith
      have hq_gt_nat : M < q (prefixBool x n ++ [true], K) := by
        have := (div_lt_div_iff_of_pos_right h2K_pos).mp hq_gt
        exact Nat.cast_lt.mp this
      simp [hq_gt_nat.le]
  let step : ℕ → List Bool := fun n =>
    Nat.rec w₀ (fun m pref =>
      if m < N then pref else pref ++ [decide (M ≤ q (pref ++ [true], K))]) n
  have hstep_le : ∀ m ≤ N, step m = w₀ := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hlt : m < N := Nat.lt_of_succ_le hm
      change (if m < N then step m else _) = w₀
      rw [if_pos hlt, ih (Nat.le_of_lt hlt)]
  have hstep_eq : ∀ n ≥ N, step n = prefixBool x n := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simpa using hstep_le N le_rfl
    | succ d ih =>
      have hge : N ≤ N + d := Nat.le_add_right N d
      have ih' := ih hge
      have hnotlt : ¬ (N + d < N) := by omega
      change (if N + d < N then step (N + d) else
        step (N + d) ++ [decide (M ≤ q (step (N + d) ++ [true], K))]) =
        prefixBool x (N + d) ++ [x (N + d)]
      rw [if_neg hnotlt, ih', ← hspec (N + d) hge]
  have hdecide_q : Computable (fun pref : List Bool => decide (M ≤ q (pref ++ [true], K))) := by
    have hq' : Computable (fun pref : List Bool => q (pref ++ [true], K)) :=
      hq.comp (Computable.pair (Computable.list_concat.comp Computable.id (Computable.const true)) (Computable.const K))
    exact (Primrec.nat_le.decide.to_comp).comp (Computable.const M) hq'
  have hstep_comp : Computable step := by
    have hlt : Computable (fun p : ℕ × ℕ × List Bool => decide (p.2.1 < N)) :=
      (Primrec.nat_lt.decide.to_comp).comp (Computable.fst.comp Computable.snd) (Computable.const N)
    have hbody : Computable (fun p : ℕ × ℕ × List Bool =>
        if p.2.1 < N then p.2.2 else p.2.2 ++ [decide (M ≤ q (p.2.2 ++ [true], K))]) := by
      refine Computable.of_eq (Computable.cond hlt (Computable.snd.comp Computable.snd)
        (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
          (hdecide_q.comp (Computable.snd.comp Computable.snd)))) ?_
      intro p; by_cases hp : p.2.1 < N <;> simp [hp]
    exact Computable.of_eq (Computable.nat_rec Computable.id (Computable.const w₀) (Computable.to₂ hbody)) (fun _ => rfl)
  have hx_eq : ∀ n, x n = if n < N then w₀.getD n false else
      decide (M ≤ q (step n ++ [true], K)) := by
    intro n
    by_cases hn : n < N
    · rw [if_pos hn]
      have hlen : n < w₀.length := by simpa [w₀, prefixBool_length] using hn
      have hget : w₀.getD n false = w₀[n] := by simp [List.getD_eq_getElem?_getD, hlen]
      rw [hget]
      exact (prefixBool_get x N ⟨n, hlen⟩).symm
    · rw [if_neg hn]
      have hge : N ≤ n := Nat.le_of_not_lt hn
      rw [hstep_eq n hge]
      exact hspec n hge
  refine Computable.of_eq ?_ (fun n => (hx_eq n).symm)
  have hlt : Computable (fun n : ℕ => decide (n < N)) :=
    (Primrec.nat_lt.decide.to_comp).comp Computable.id (Computable.const N)
  have hget : Computable (fun n : ℕ => w₀.getD n false) :=
    (Primrec.list_getD false).to_comp.comp (Computable.const w₀) Computable.id
  refine Computable.of_eq (Computable.cond hlt hget (hdecide_q.comp hstep_comp)) ?_
  intro n; by_cases hn : n < N <;> simp [hn]

end AtomComputability

section DiracAndPushforward

private lemma dirac_cantor_computable (x : ℕ → Bool) :
    OMA.S_mo_499442.IsComputableMeasure OMA.S_mo_499442.cantorCyl
      {OMA.S_mo_499442.cantorOracle x} (Measure.dirac x) := by
  let check : List Bool → ℕ → Bool := fun w n =>
    Nat.rec true (fun i acc => acc && (decide ((if x i then 1 else 0) = (if w.getD i false then 1 else 0)))) n
  let q : List Bool × ℕ → ℕ := fun p =>
    cond (check p.1 p.1.length) (2 ^ p.2) 0
  have hcheck : ComputableIn {OMA.S_mo_499442.cantorOracle x} (fun w : List Bool => check w w.length) := by
    have horac : ComputableIn {OMA.S_mo_499442.cantorOracle x}
        (fun p : List Bool × ℕ × Bool => if x p.2.1 then 1 else 0) := by
      refine computableIn_of_oracle_apply (Set.mem_singleton _)
        (Computable.fst.comp Computable.snd) (fun p => ?_)
      simp [OMA.S_mo_499442.cantorOracle]
    have hget : Computable (fun p : List Bool × ℕ × Bool => if p.1.getD p.2.1 false then 1 else 0) := by
      have hg : Computable (fun p : List Bool × ℕ × Bool => p.1.getD p.2.1 false) :=
        (Primrec.list_getD false).to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
      exact Computable.of_eq (Computable.cond hg (Computable.const 1) (Computable.const 0))
        (fun p => by cases p.1.getD p.2.1 false <;> rfl)
    have heq_b : ComputableIn {OMA.S_mo_499442.cantorOracle x}
        (fun p : List Bool × ℕ × Bool =>
          decide ((if x p.2.1 then 1 else 0) = (if p.1.getD p.2.1 false then 1 else 0))) :=
      computableIn_comp (Primrec.eq.decide.to_comp.computableIn)
        (computableIn_pair horac hget.computableIn)
    have hand : Computable (fun q : Bool × Bool => q.1 && q.2) :=
      Computable.of_eq (Computable.cond Computable.fst Computable.snd (Computable.const false))
        (fun q => by cases q.1 <;> rfl)
    have hstep : ComputableIn {OMA.S_mo_499442.cantorOracle x}
        (fun p : List Bool × ℕ × Bool =>
          p.2.2 && decide ((if x p.2.1 then 1 else 0) = (if p.1.getD p.2.1 false then 1 else 0))) :=
      computableIn_comp hand.computableIn
        (computableIn_pair (Computable.snd.comp Computable.snd).computableIn heq_b)
    exact computableIn_nat_rec ((Primrec.list_length (α := Bool)).to_comp.computableIn)
      (Computable.const true).computableIn hstep
  have hpow : Computable (fun k : ℕ => (2 : ℕ) ^ k) := computable_pow2
  have hq_comp : ComputableIn {OMA.S_mo_499442.cantorOracle x} q := by
    have hcond : Computable (fun t : Bool × ℕ => cond t.1 (2 ^ t.2) 0) :=
      Computable.cond Computable.fst (hpow.comp Computable.snd) (Computable.const 0)
    exact computableIn_comp hcond.computableIn
      (computableIn_pair (computableIn_comp hcheck Computable.fst.computableIn) Computable.snd.computableIn)
  refine ⟨q, hq_comp, fun w k => ?_⟩
  have hcheck_iff : check w w.length = true ↔ x ∈ OMA.S_mo_499442.cantorCyl w := by
    suffices ∀ m ≤ w.length, check w m = true ↔ ∀ i : Fin m, x i.1 = w.getD i.1 false by
      have := this w.length le_rfl
      rw [this]
      constructor
      · intro h i
        have hi : w.getD i.1 false = w[i.1] := by simp [List.getD_eq_getElem?_getD, i.2]
        rw [← hi]
        exact h i
      · intro h i
        have hi : w.getD i.1 false = w[i.1] := by simp [List.getD_eq_getElem?_getD, i.2]
        rw [hi]
        exact h i
    intro m hm
    induction m with
    | zero => simp [check]
    | succ m ih =>
      have ih' := ih (Nat.le_of_succ_le hm)
      change (check w m && decide ((if x m then 1 else 0) = (if w.getD m false then 1 else 0))) = true ↔ _
      rw [Bool.and_eq_true, ih']
      constructor
      · rintro ⟨h1, h2⟩ i
        rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hlt | heq
        · exact h1 ⟨i.1, hlt⟩
        · simp only [decide_eq_true_eq] at h2
          rw [heq]
          cases hxm : x m <;> cases hwm : w.getD m false <;> simp_all
      · intro h
        refine ⟨fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
        simp only [decide_eq_true_eq]
        rw [h ⟨m, Nat.lt_succ_self m⟩]
  rw [Measure.dirac_apply' _ (measurableSet_cantorCyl w)]
  by_cases hxmem : x ∈ OMA.S_mo_499442.cantorCyl w
  · have hc : check w w.length = true := hcheck_iff.mpr hxmem
    simp [q, hc, Set.indicator_of_mem hxmem]
  · have hc : check w w.length = false := Bool.eq_false_iff.mpr (mt hcheck_iff.mp hxmem)
    simp [q, hc, Set.indicator_of_notMem hxmem]

private lemma dirac_baire_computable (x : ℕ → ℕ) :
    OMA.S_mo_499442.IsComputableMeasure OMA.S_mo_499442.baireCyl
      {OMA.S_mo_499442.baireOracle x} (Measure.dirac x) := by
  let check : List ℕ → ℕ → Bool := fun w n =>
    Nat.rec true (fun i acc => acc && decide (x i = w.getD i 0)) n
  let q : List ℕ × ℕ → ℕ := fun p =>
    cond (check p.1 p.1.length) (2 ^ p.2) 0
  have hcheck : ComputableIn {OMA.S_mo_499442.baireOracle x} (fun w : List ℕ => check w w.length) := by
    have horac : ComputableIn {OMA.S_mo_499442.baireOracle x}
        (fun p : List ℕ × ℕ × Bool => x p.2.1) := by
      refine computableIn_of_oracle_apply (Set.mem_singleton _)
        (Computable.fst.comp Computable.snd) (fun p => ?_)
      simp [OMA.S_mo_499442.baireOracle]
    have hget : Computable (fun p : List ℕ × ℕ × Bool => p.1.getD p.2.1 0) :=
      (Primrec.list_getD 0).to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
    have heq_b : ComputableIn {OMA.S_mo_499442.baireOracle x}
        (fun p : List ℕ × ℕ × Bool => decide (x p.2.1 = p.1.getD p.2.1 0)) :=
      computableIn_comp (Primrec.eq.decide.to_comp.computableIn)
        (computableIn_pair horac hget.computableIn)
    have hand : Computable (fun q : Bool × Bool => q.1 && q.2) :=
      Computable.of_eq (Computable.cond Computable.fst Computable.snd (Computable.const false))
        (fun q => by cases q.1 <;> rfl)
    have hstep : ComputableIn {OMA.S_mo_499442.baireOracle x}
        (fun p : List ℕ × ℕ × Bool => p.2.2 && decide (x p.2.1 = p.1.getD p.2.1 0)) :=
      computableIn_comp hand.computableIn
        (computableIn_pair (Computable.snd.comp Computable.snd).computableIn heq_b)
    exact computableIn_nat_rec ((Primrec.list_length (α := ℕ)).to_comp.computableIn)
      (Computable.const true).computableIn hstep
  have hpow : Computable (fun k : ℕ => (2 : ℕ) ^ k) := computable_pow2
  have hq_comp : ComputableIn {OMA.S_mo_499442.baireOracle x} q := by
    have hcond : Computable (fun t : Bool × ℕ => cond t.1 (2 ^ t.2) 0) :=
      Computable.cond Computable.fst (hpow.comp Computable.snd) (Computable.const 0)
    exact computableIn_comp hcond.computableIn
      (computableIn_pair (computableIn_comp hcheck Computable.fst.computableIn) Computable.snd.computableIn)
  refine ⟨q, hq_comp, fun w k => ?_⟩
  have hcheck_iff : check w w.length = true ↔ x ∈ OMA.S_mo_499442.baireCyl w := by
    suffices ∀ m ≤ w.length, check w m = true ↔ ∀ i : Fin m, x i.1 = w.getD i.1 0 by
      have := this w.length le_rfl
      rw [this]
      constructor
      · intro h i
        have hi : w.getD i.1 0 = w[i.1] := by simp [List.getD_eq_getElem?_getD, i.2]
        rw [← hi]
        exact h i
      · intro h i
        have hi : w.getD i.1 0 = w[i.1] := by simp [List.getD_eq_getElem?_getD, i.2]
        rw [hi]
        exact h i
    intro m hm
    induction m with
    | zero => simp [check]
    | succ m ih =>
      have ih' := ih (Nat.le_of_succ_le hm)
      change (check w m && decide (x m = w.getD m 0)) = true ↔ _
      rw [Bool.and_eq_true, ih']
      constructor
      · rintro ⟨h1, h2⟩ i
        rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hlt | heq
        · exact h1 ⟨i.1, hlt⟩
        · simp only [decide_eq_true_eq] at h2
          rw [heq, h2]
      · intro h
        refine ⟨fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
        simp only [decide_eq_true_eq]
        exact h ⟨m, Nat.lt_succ_self m⟩
  rw [Measure.dirac_apply' _ (measurableSet_baireCyl w)]
  by_cases hxmem : x ∈ OMA.S_mo_499442.baireCyl w
  · have hc : check w w.length = true := hcheck_iff.mpr hxmem
    simp [q, hc, Set.indicator_of_mem hxmem]
  · have hc : check w w.length = false := Bool.eq_false_iff.mpr (mt hcheck_iff.mp hxmem)
    simp [q, hc, Set.indicator_of_notMem hxmem]

private lemma pushforward_ml_random
    (F : (ℕ → ℕ) → (ℕ → Bool)) (μ : Measure (ℕ → ℕ)) (O : Set (ℕ →. ℕ))
    (hF : Measurable F)
    (hpull : ∃ pull : List Bool × ℕ → Option (List ℕ),
      ComputableIn O pull ∧
      ∀ w, F ⁻¹' OMA.S_mo_499442.cantorCyl w =
        ⋃ k : ℕ, match pull (w, k) with | some u => OMA.S_mo_499442.baireCyl u | none => ∅)
    (x : ℕ → ℕ) (hx : OMA.S_mo_499442.IsMLRandom OMA.S_mo_499442.baireCyl O μ x) :
    OMA.S_mo_499442.IsMLRandom OMA.S_mo_499442.cantorCyl O (Measure.map F μ) (F x) := by
  rcases hpull with ⟨pull, hpull_comp, hpull_eq⟩
  intro U hU hFx
  rcases hU with ⟨e, he_comp, he_eq, he_meas⟩
  let e' : ℕ × ℕ → Option (List ℕ) := fun p =>
    match e (p.1, (Nat.unpair p.2).1) with
    | some w => pull (w, (Nat.unpair p.2).2)
    | none => none
  have he'_comp : ComputableIn O e' := by
    let g1 : ℕ × ℕ → Option (List Bool) × ℕ := fun p =>
      (e (p.1, (Nat.unpair p.2).1), (Nat.unpair p.2).2)
    have hg1 : ComputableIn O g1 := by
      have hfst : Computable (fun p : ℕ × ℕ => (p.1, (Nat.unpair p.2).1)) :=
        Computable.pair Computable.fst (Computable.fst.comp (Computable.unpair.comp Computable.snd))
      have hsnd : Computable (fun p : ℕ × ℕ => (Nat.unpair p.2).2) :=
        Computable.snd.comp (Computable.unpair.comp Computable.snd)
      exact computableIn_pair (computableIn_comp he_comp hfst.computableIn) hsnd.computableIn
    let getFlag : Option (List Bool) × ℕ → Bool := fun t => t.1.isSome
    let getArg : Option (List Bool) × ℕ → List Bool × ℕ := fun t => (t.1.getD [], t.2)
    have hflag : Computable getFlag :=
      Computable.of_eq (Computable.option_casesOn Computable.fst (Computable.const false) (Computable.to₂ (Computable.const true)))
        (fun t => by cases ht : t.1 <;> simp [getFlag, ht])
    have harg : Computable getArg :=
      Computable.pair (Computable.option_getD Computable.fst (Computable.const [])) Computable.snd
    have hpull_arg : ComputableIn O (fun t : Option (List Bool) × ℕ => pull (getArg t)) :=
      computableIn_comp hpull_comp harg.computableIn
    have hcomb : Computable (fun p : Bool × Option (List ℕ) => if p.1 = true then p.2 else none) :=
      Computable.of_eq (Computable.cond Computable.fst Computable.snd (Computable.const none))
        (fun p => by cases p.1 <;> rfl)
    have he'_raw : ComputableIn O (fun p : ℕ × ℕ => if getFlag (g1 p) = true then pull (getArg (g1 p)) else none) :=
      computableIn_comp hcomb.computableIn
        (computableIn_pair (computableIn_comp hflag.computableIn hg1) (computableIn_comp hpull_arg hg1))
    refine computableIn_of_eq he'_raw (fun p => ?_)
    simp only [e', getFlag, getArg, g1]
    cases e (p.1, (Nat.unpair p.2).1) <;> simp
  have he'_eq : ∀ n, OMA.S_mo_499442.enumOpen OMA.S_mo_499442.baireCyl e' n = F ⁻¹' (U n) := by
    intro n
    rw [he_eq n]
    ext y
    simp only [OMA.S_mo_499442.enumOpen, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨m, hm⟩
      cases henm : e (n, (Nat.unpair m).1) with
      | none => simp [e', henm] at hm
      | some w =>
        simp only [e', henm] at hm
        refine ⟨(Nat.unpair m).1, ?_⟩
        rw [henm]
        have hmem : y ∈ F ⁻¹' OMA.S_mo_499442.cantorCyl w := by
          rw [hpull_eq w]
          exact Set.mem_iUnion.mpr ⟨(Nat.unpair m).2, by cases hp : pull (w, (Nat.unpair m).2) <;> simp_all⟩
        exact hmem
    · rintro ⟨k, hk⟩
      cases henk : e (n, k) with
      | none => simp [henk] at hk
      | some w =>
        simp only [henk] at hk
        have hmem : y ∈ F ⁻¹' OMA.S_mo_499442.cantorCyl w := hk
        rw [hpull_eq w] at hmem
        rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
        refine ⟨Nat.pair k j, ?_⟩
        simp only [e', Nat.unpair_pair, henk]
        cases hp : pull (w, j) <;> simp_all
  have htest : OMA.S_mo_499442.IsMLTest OMA.S_mo_499442.baireCyl O μ (fun n => F ⁻¹' (U n)) := by
    refine ⟨_, he'_comp, fun n => (he'_eq n).symm, fun n => ?_⟩
    have hUm : MeasurableSet (U n) := by
      rw [he_eq n]
      exact measurableSet_enumOpen _ measurableSet_cantorCyl e n
    rw [← Measure.map_apply hF hUm]
    exact he_meas n
  exact hx (fun n => F ⁻¹' (U n)) htest (by simpa [Set.mem_iInter] using hFx)

end DiracAndPushforward

section BaireToCantor

private lemma baireToCantorAux_lt (x : ℕ → ℕ) :
    ∀ (p k r : ℕ), p < r → OMA.S_mo_499442.baireToCantorAux x k r p = true := by
  intro p
  induction p with
  | zero =>
    intro k r hpr
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpr) with ⟨r', rfl⟩
    rfl
  | succ p ih =>
    intro k r hpr
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hpr)) with ⟨r', rfl⟩
    exact ih k r' (Nat.lt_of_succ_lt_succ hpr)

private lemma baireToCantorAux_eq (x : ℕ → ℕ) :
    ∀ (r k : ℕ), OMA.S_mo_499442.baireToCantorAux x k r r = false := by
  intro r
  induction r with
  | zero => intro k; rfl
  | succ r ih => intro k; exact ih k

private lemma baireToCantorAux_ge (x : ℕ → ℕ) :
    ∀ (p k r : ℕ), r + 1 ≤ p →
      OMA.S_mo_499442.baireToCantorAux x k r p =
        OMA.S_mo_499442.baireToCantorAux x (k + 1) (x (k + 1)) (p - (r + 1)) := by
  intro p
  induction p with
  | zero => intro k r h; omega
  | succ p ih =>
    intro k r h
    cases r with
    | zero => rfl
    | succ r' =>
      change OMA.S_mo_499442.baireToCantorAux x k r' p = _
      have := ih k r' (by omega)
      simpa [Nat.succ_sub_succ] using this

private def blockStart (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockStart x k + x k + 1

private lemma baireToCantor_blockStart (x : ℕ → ℕ) (k : ℕ) :
    ∀ p, OMA.S_mo_499442.baireToCantor x (blockStart x k + p) =
      OMA.S_mo_499442.baireToCantorAux x k (x k) p := by
  induction k with
  | zero => intro p; simp [blockStart, OMA.S_mo_499442.baireToCantor]
  | succ k ih =>
    intro p
    have h1 : blockStart x (k + 1) + p = blockStart x k + (x k + 1 + p) := by
      simp [blockStart]; omega
    rw [h1, ih (x k + 1 + p), baireToCantorAux_ge x (x k + 1 + p) k (x k) (by omega)]
    simp

private lemma baireToCantor_injective : Function.Injective OMA.S_mo_499442.baireToCantor := by
  intro x y hxy
  have hmain : ∀ k, x k = y k ∧ blockStart x k = blockStart y k := by
    intro k
    induction k with
    | zero =>
      have hx_false : OMA.S_mo_499442.baireToCantor x (x 0) = false :=
        baireToCantorAux_eq x (x 0) 0
      have hy_false : OMA.S_mo_499442.baireToCantor y (y 0) = false :=
        baireToCantorAux_eq y (y 0) 0
      have heq : x 0 = y 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hy_true : OMA.S_mo_499442.baireToCantor y (x 0) = true :=
            baireToCantorAux_lt y (x 0) 0 (y 0) hlt
          rw [← hxy, hx_false] at hy_true
          exact Bool.false_ne_true hy_true
        · have hx_true : OMA.S_mo_499442.baireToCantor x (y 0) = true :=
            baireToCantorAux_lt x (y 0) 0 (x 0) hgt
          rw [hxy, hy_false] at hx_true
          exact Bool.false_ne_true hx_true
      exact ⟨heq, rfl⟩
    | succ k ih =>
      rcases ih with ⟨hxk, hbk⟩
      have hbs : blockStart x (k + 1) = blockStart y (k + 1) := by
        simp [blockStart, hxk, hbk]
      have hx_false : OMA.S_mo_499442.baireToCantor x (blockStart x (k + 1) + x (k + 1)) = false := by
        rw [baireToCantor_blockStart, baireToCantorAux_eq]
      have hy_false : OMA.S_mo_499442.baireToCantor y (blockStart y (k + 1) + y (k + 1)) = false := by
        rw [baireToCantor_blockStart, baireToCantorAux_eq]
      have heq : x (k + 1) = y (k + 1) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hy_true : OMA.S_mo_499442.baireToCantor y (blockStart y (k + 1) + x (k + 1)) = true := by
            rw [baireToCantor_blockStart]
            exact baireToCantorAux_lt y _ _ _ hlt
          rw [← hbs, ← hxy, hx_false] at hy_true
          exact Bool.false_ne_true hy_true
        · have hx_true : OMA.S_mo_499442.baireToCantor x (blockStart x (k + 1) + y (k + 1)) = true := by
            rw [baireToCantor_blockStart]
            exact baireToCantorAux_lt x _ _ _ hgt
          rw [hbs, hxy, hy_false] at hx_true
          exact Bool.false_ne_true hx_true
      exact ⟨heq, hbs⟩
  ext k
  exact (hmain k).1

private lemma measurable_baireToCantorAux (p : ℕ) :
    ∀ k r, Measurable (fun x : ℕ → ℕ => OMA.S_mo_499442.baireToCantorAux x k r p) := by
  induction p with
  | zero => intro k r; cases r <;> exact measurable_const
  | succ p ih =>
    intro k r
    cases r with
    | zero =>
      intro s hs
      have heq : (fun x : ℕ → ℕ => OMA.S_mo_499442.baireToCantorAux x (k + 1) (x (k + 1)) p) ⁻¹' s =
          ⋃ m : ℕ, {x : ℕ → ℕ | x (k + 1) = m} ∩
            ((fun x : ℕ → ℕ => OMA.S_mo_499442.baireToCantorAux x (k + 1) m p) ⁻¹' s) := by
        ext x
        simp
      change MeasurableSet ((fun x : ℕ → ℕ =>
        OMA.S_mo_499442.baireToCantorAux x (k + 1) (x (k + 1)) p) ⁻¹' s)
      rw [heq]
      refine MeasurableSet.iUnion fun m => ?_
      exact ((measurable_pi_apply (k + 1)) (MeasurableSet.singleton m)).inter (ih (k + 1) m hs)
    | succ r' => exact ih k r'

private lemma measurable_baireToCantor : Measurable OMA.S_mo_499442.baireToCantor := by
  refine measurable_pi_iff.mpr fun n => ?_
  intro s hs
  have heq : (fun x : ℕ → ℕ => OMA.S_mo_499442.baireToCantor x n) ⁻¹' s =
      ⋃ m : ℕ, {x : ℕ → ℕ | x 0 = m} ∩
        ((fun x : ℕ → ℕ => OMA.S_mo_499442.baireToCantorAux x 0 m n) ⁻¹' s) := by
    ext x
    simp [OMA.S_mo_499442.baireToCantor]
  rw [heq]
  refine MeasurableSet.iUnion fun m => ?_
  exact ((measurable_pi_apply 0) (MeasurableSet.singleton m)).inter (measurable_baireToCantorAux n 0 m hs)

private def countFalseAux (y : ℕ → Bool) : ℕ → ℕ :=
  fun n => Nat.rec (if y 0 then 0 else 1) (fun i acc => acc + if y (i + 1) then 0 else 1) n

private lemma baireToCantor_turing_equiv (x : ℕ → ℕ) :
    TuringEquivalent (OMA.S_mo_499442.cantorOracle (OMA.S_mo_499442.baireToCantor x))
      (OMA.S_mo_499442.baireOracle x) := by
  constructor
  · let state : ℕ → ℕ × ℕ := fun n =>
      Nat.rec (0, x 0) (fun _ st => if st.2 = 0 then (st.1 + 1, x (st.1 + 1)) else (st.1, st.2 - 1)) n
    have hstate_spec : ∀ n,
        OMA.S_mo_499442.baireToCantor x n =
          OMA.S_mo_499442.baireToCantorAux x (state n).1 (state n).2 0 := by
      suffices ∀ m n, OMA.S_mo_499442.baireToCantorAux x (state m).1 (state m).2 n =
          OMA.S_mo_499442.baireToCantor x (m + n) by
        intro n
        simpa using (this n 0).symm
      intro m
      induction m with
      | zero => intro n; simp [state, OMA.S_mo_499442.baireToCantor]
      | succ m ih =>
        intro n
        have ih' := ih (n + 1)
        have hsum : m + (n + 1) = m + 1 + n := by omega
        rw [hsum] at ih'
        rw [← ih']
        have hst1 : state (m + 1) = if (state m).2 = 0 then ((state m).1 + 1, x ((state m).1 + 1)) else ((state m).1, (state m).2 - 1) := rfl
        cases hst : (state m).2 with
        | zero =>
          rw [hst1, hst]
          rfl
        | succ r' =>
          rw [hst1, hst]
          rfl
    have horac : ComputableIn {OMA.S_mo_499442.baireOracle x} x := by
      refine computableIn_of_oracle_apply (Set.mem_singleton _) Computable.id (fun n => ?_)
      simp [OMA.S_mo_499442.baireOracle]
    have hstate_comp : ComputableIn {OMA.S_mo_499442.baireOracle x} state := by
      have h0 : ComputableIn {OMA.S_mo_499442.baireOracle x}
          (fun p : ℕ × ℕ × ℕ × ℕ => decide (p.2.2.2 = 0)) :=
        ((Primrec.eq.decide.to_comp).comp (Computable.snd.comp (Computable.snd.comp Computable.snd)) (Computable.const 0)).computableIn
      have h1 : ComputableIn {OMA.S_mo_499442.baireOracle x}
          (fun p : ℕ × ℕ × ℕ × ℕ => (p.2.2.1 + 1, x (p.2.2.1 + 1))) := by
        have hfst : Computable (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 + 1) :=
          Computable.succ.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
        exact computableIn_pair hfst.computableIn (computableIn_comp horac hfst.computableIn)
      have h2 : Computable (fun p : ℕ × ℕ × ℕ × ℕ => (p.2.2.1, p.2.2.2 - 1)) :=
        Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
          (Computable.pred.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      have hcond : Computable (fun t : Bool × (ℕ × ℕ) × (ℕ × ℕ) => cond t.1 t.2.1 t.2.2) :=
        Computable.cond Computable.fst (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
      have hstep : ComputableIn {OMA.S_mo_499442.baireOracle x}
          (fun p : ℕ × ℕ × ℕ × ℕ => if p.2.2.2 = 0 then (p.2.2.1 + 1, x (p.2.2.1 + 1)) else (p.2.2.1, p.2.2.2 - 1)) := by
        refine computableIn_of_eq (computableIn_comp hcond.computableIn (computableIn_pair h0 (computableIn_pair h1 h2.computableIn))) (fun p => ?_)
        by_cases hp : p.2.2.2 = 0 <;> simp [hp]
      exact computableIn_nat_rec Computable.id.computableIn
        (computableIn_pair (Computable.const 0).computableIn (computableIn_comp horac (Computable.const 0).computableIn)) hstep
    have hbit : ComputableIn {OMA.S_mo_499442.baireOracle x}
        (fun n => if OMA.S_mo_499442.baireToCantor x n then 1 else 0) := by
      have hdec : Computable (fun st : ℕ × ℕ => if st.2 = 0 then 0 else 1) :=
        Computable.of_eq (Computable.cond ((Primrec.eq.decide.to_comp).comp Computable.snd (Computable.const 0))
          (Computable.const 0) (Computable.const 1)) (fun st => by by_cases h : st.2 = 0 <;> simp [h])
      refine computableIn_of_eq (computableIn_comp hdec.computableIn hstate_comp) (fun n => ?_)
      rw [hstate_spec n]
      cases (state n).2 <;> simp [OMA.S_mo_499442.baireToCantorAux]
    change RecursiveIn {OMA.S_mo_499442.baireOracle x} (fun n => Part.some (if OMA.S_mo_499442.baireToCantor x n = true then 1 else 0))
    exact hbit
  · let y := OMA.S_mo_499442.baireToCantor x
    have hy_comp : ComputableIn {OMA.S_mo_499442.cantorOracle y} (fun n => if y n then 1 else 0) := by
      refine computableIn_of_oracle_apply (Set.mem_singleton _) Computable.id (fun n => ?_)
      simp [OMA.S_mo_499442.cantorOracle]
    let countFalse : ℕ → ℕ := countFalseAux y
    have hcount_comp : ComputableIn {OMA.S_mo_499442.cantorOracle y} countFalse := by
      have h0 : ComputableIn {OMA.S_mo_499442.cantorOracle y} (fun _ : ℕ => if y 0 then 0 else 1) := by
        have hz : Computable (fun b : ℕ => if b = 0 then 1 else 0) :=
          Computable.of_eq (Computable.cond ((Primrec.eq.decide.to_comp).comp Computable.id (Computable.const 0))
            (Computable.const 1) (Computable.const 0)) (fun b => by by_cases h : b = 0 <;> simp [h])
        have hc := computableIn_comp hz.computableIn (computableIn_comp hy_comp (Computable.const (α := ℕ) 0).computableIn)
        refine computableIn_of_eq hc (fun _ => ?_)
        cases y 0 <;> simp
      have hbit1 : ComputableIn {OMA.S_mo_499442.cantorOracle y}
          (fun p : ℕ × ℕ × ℕ => if y (p.2.1 + 1) then 0 else 1) := by
        have hz : Computable (fun b : ℕ => if b = 0 then 1 else 0) :=
          Computable.of_eq (Computable.cond ((Primrec.eq.decide.to_comp).comp Computable.id (Computable.const 0))
            (Computable.const 1) (Computable.const 0)) (fun b => by by_cases h : b = 0 <;> simp [h])
        have hs : Computable (fun p : ℕ × ℕ × ℕ => p.2.1 + 1) :=
          Computable.succ.comp ((Computable.fst (α := ℕ) (β := ℕ)).comp (Computable.snd (α := ℕ) (β := ℕ × ℕ)))
        have hc := computableIn_comp hz.computableIn (computableIn_comp hy_comp hs.computableIn)
        refine computableIn_of_eq hc (fun p => ?_)
        cases y (p.2.1 + 1) <;> simp
      have hadd : Computable (fun q : ℕ × ℕ => q.1 + q.2) := Primrec.nat_add.to_comp
      have hsnd2 : Computable (fun p : ℕ × ℕ × ℕ => p.2.2) :=
        (Computable.snd (α := ℕ) (β := ℕ)).comp (Computable.snd (α := ℕ) (β := ℕ × ℕ))
      have hstep : ComputableIn {OMA.S_mo_499442.cantorOracle y}
          (fun p : ℕ × ℕ × ℕ => p.2.2 + if y (p.2.1 + 1) then 0 else 1) :=
        computableIn_comp hadd.computableIn (computableIn_pair hsnd2.computableIn hbit1)
      exact computableIn_nat_rec Computable.id.computableIn h0 hstep
    have hcount_mono : Monotone countFalse := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        have : countFalse (a + d) ≤ countFalse (a + (d + 1)) := by
          change countFalse (a + d) ≤ countFalse (a + d) + (if y (a + d + 1) then 0 else 1)
          omega
        exact (ih (Nat.le_add_right a d)).trans this
    have hcount_block : ∀ k, countFalse (blockStart x k + x k) = k + 1 ∧
        ∀ j < blockStart x k + x k, countFalse j ≤ k := by
      intro k
      induction k with
      | zero =>
        have h0 : ∀ j < x 0, countFalse j = 0 := by
          intro j hj
          induction j with
          | zero =>
            have ht : y 0 = true := baireToCantorAux_lt x 0 0 (x 0) hj
            simp [countFalse, countFalseAux, ht]
          | succ j' ihj =>
            have ht : y (j' + 1) = true := baireToCantorAux_lt x (j' + 1) 0 (x 0) hj
            have ihj' := ihj (Nat.lt_of_succ_lt hj)
            change countFalse j' + (if y (j' + 1) then 0 else 1) = 0
            rw [ihj', ht]
            simp
        have hx0 : countFalse (blockStart x 0 + x 0) = 1 := by
          have hf : y (x 0) = false := baireToCantorAux_eq x (x 0) 0
          cases hxz : x 0 with
          | zero =>
            simp [blockStart, countFalse, countFalseAux, show y 0 = false by simpa [hxz] using hf]
          | succ m =>
            have hm : countFalse m = 0 := h0 m (by omega)
            simp only [blockStart, Nat.zero_add]
            change countFalse m + (if y (m + 1) then 0 else 1) = 1
            rw [hm, show y (m + 1) = false by simpa [hxz] using hf]
            simp
        refine ⟨hx0, fun j hj => ?_⟩
        simp [blockStart] at hj
        rw [h0 j hj]
      | succ k ih =>
        rcases ih with ⟨ih_eq, ih_lt⟩
        have htr : ∀ p < x (k + 1), countFalse (blockStart x k + x k + 1 + p) = k + 1 := by
          intro p hp
          induction p with
          | zero =>
            have ht : y (blockStart x k + x k + 1) = true := by
              have hbs : blockStart x k + x k + 1 = blockStart x (k + 1) + 0 := by simp [blockStart]
              dsimp only [y]
              rw [hbs, baireToCantor_blockStart]
              exact baireToCantorAux_lt x 0 (k + 1) (x (k + 1)) hp
            change countFalse (blockStart x k + x k) + (if y (blockStart x k + x k + 1) then 0 else 1) = k + 1
            rw [ih_eq, ht]
            simp
          | succ p' ihp =>
            have ht : y (blockStart x k + x k + 1 + p' + 1) = true := by
              have hbs : blockStart x k + x k + 1 + p' + 1 = blockStart x (k + 1) + (p' + 1) := by
                simp [blockStart]; omega
              dsimp only [y]
              rw [hbs, baireToCantor_blockStart]
              exact baireToCantorAux_lt x (p' + 1) (k + 1) (x (k + 1)) hp
            have ihp' := ihp (Nat.lt_of_succ_lt hp)
            change countFalse (blockStart x k + x k + 1 + p') +
              (if y (blockStart x k + x k + 1 + p' + 1) then 0 else 1) = k + 1
            rw [ihp', ht]
            simp
        have hfl : y (blockStart x (k + 1) + x (k + 1)) = false := by
          dsimp only [y]
          rw [baireToCantor_blockStart, baireToCantorAux_eq]
        have heq_succ : countFalse (blockStart x (k + 1) + x (k + 1)) = k + 2 := by
          cases hxk : x (k + 1) with
          | zero =>
            have h1 : blockStart x (k + 1) + 0 = blockStart x k + x k + 1 := by simp [blockStart]
            rw [h1]
            change countFalse (blockStart x k + x k) + (if y (blockStart x k + x k + 1) then 0 else 1) = k + 2
            rw [ih_eq, show y (blockStart x k + x k + 1) = false by simpa [h1, hxk] using hfl]
            simp
          | succ m =>
            have h1 : blockStart x (k + 1) + (m + 1) = blockStart x k + x k + 1 + m + 1 := by
              simp [blockStart]; omega
            have hm := htr m (by omega)
            rw [h1]
            change countFalse (blockStart x k + x k + 1 + m) +
              (if y (blockStart x k + x k + 1 + m + 1) then 0 else 1) = k + 2
            rw [hm, show y (blockStart x k + x k + 1 + m + 1) = false by simpa [h1, hxk] using hfl]
            simp
        refine ⟨heq_succ, fun j hj => ?_⟩
        by_cases hj1 : j ≤ blockStart x k + x k
        · exact (hcount_mono hj1).trans (by omega)
        · have hge : blockStart x k + x k + 1 ≤ j := by omega
          have hlt : j - (blockStart x k + x k + 1) < x (k + 1) := by
            simp [blockStart] at hj
            omega
          have hj_eq : j = blockStart x k + x k + 1 + (j - (blockStart x k + x k + 1)) := by omega
          rw [hj_eq, htr _ hlt]
    let pos : ℕ → ℕ := fun k => blockStart x k + x k
    have hpos_comp : ComputableIn {OMA.S_mo_499442.cantorOracle y} pos := by
      have hc : ComputableIn {OMA.S_mo_499442.cantorOracle y} (fun q : ℕ × ℕ => (q.1 + 1, countFalse q.2)) :=
        computableIn_pair (Computable.succ.comp (Computable.fst (α := ℕ) (β := ℕ))).computableIn
          (computableIn_comp hcount_comp (Computable.snd (α := ℕ) (β := ℕ)).computableIn)
      have hle : Computable (fun q : ℕ × ℕ => decide (q.1 ≤ q.2)) :=
        Primrec.nat_le.decide.to_comp
      have hp_pos := computableIn_comp hle.computableIn hc
      refine computableIn_rfind (p := fun k n => decide (Nat.succ k ≤ countFalse n)) (f := pos) hp_pos (fun k => ?_)
      · refine ⟨by simp only [decide_eq_true_eq]; rw [(hcount_block k).1], fun m hm => ?_⟩
        simp only [decide_eq_false_iff_not, not_le]
        exact Nat.lt_succ_of_le ((hcount_block k).2 m hm)
    have hx_comp : ComputableIn {OMA.S_mo_499442.cantorOracle y} x := by
      have hcases : ComputableIn {OMA.S_mo_499442.cantorOracle y}
          (fun k => Nat.casesOn (motive := fun _ => ℕ) k (pos 0) (fun k' => pos (k' + 1) - (pos k' + 1))) := by
        have hz : ComputableIn {OMA.S_mo_499442.cantorOracle y} (fun _ : ℕ => pos 0) :=
          computableIn_comp hpos_comp (Computable.const 0).computableIn
        have hsub : Computable (fun q : ℕ × ℕ => q.1 - q.2) := Primrec.nat_sub.to_comp
        have hs : ComputableIn {OMA.S_mo_499442.cantorOracle y}
            (fun p : ℕ × ℕ × ℕ => pos (p.2.1 + 1) - (pos p.2.1 + 1)) := by
          have hp1 := computableIn_comp hpos_comp
            (Computable.succ.comp ((Computable.fst (α := ℕ) (β := ℕ)).comp (Computable.snd (α := ℕ) (β := ℕ × ℕ)))).computableIn
          have hp0 := computableIn_comp hpos_comp
            ((Computable.fst (α := ℕ) (β := ℕ)).comp (Computable.snd (α := ℕ) (β := ℕ × ℕ))).computableIn
          exact computableIn_comp hsub.computableIn
            (computableIn_pair hp1 (computableIn_comp Computable.succ.computableIn hp0))
        have hc := computableIn_nat_rec Computable.id.computableIn hz hs
        refine computableIn_of_eq hc (fun k => ?_)
        cases k with
        | zero => rfl
        | succ k' => rfl
      refine computableIn_of_eq hcases (fun k => ?_)
      cases k with
      | zero => simp [pos, blockStart]
      | succ k' => simp [pos, blockStart]
    exact computableIn_to_turingReducible hx_comp

private def parseCantorStep : List ℕ × ℕ → Bool → List ℕ × ℕ
  | (acc, cur), true => (acc, cur + 1)
  | (acc, cur), false => (acc ++ [cur], 0)

private def parseCantor (w : List Bool) : List ℕ × ℕ :=
  w.foldl parseCantorStep ([], 0)

private lemma parseCantor_append (w : List Bool) (b : Bool) :
    parseCantor (w ++ [b]) = parseCantorStep (parseCantor w) b := by
  simp [parseCantor]

private lemma parseCantor_len (w : List Bool) :
    w.length = (parseCantor w).1.foldl (fun s a => s + a + 1) 0 + (parseCantor w).2 := by
  induction w using List.reverseRecOn with
  | nil => simp [parseCantor]
  | append_singleton w b ih =>
    rw [parseCantor_append]
    cases b <;> simp [parseCantorStep] at ih ⊢ <;> omega

private lemma blockStart_eq_foldl (x : ℕ → ℕ) (k : ℕ) :
    blockStart x k = (List.ofFn (fun i : Fin k => x i.1)).foldl (fun s a => s + a + 1) 0 := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih =>
    rw [List.ofFn_succ']
    simp [List.concat_eq_append, blockStart, ih]

private lemma cantorCyl_append_singleton (w : List Bool) (b : Bool) :
    OMA.S_mo_499442.cantorCyl (w ++ [b]) =
      OMA.S_mo_499442.cantorCyl w ∩ {y | y w.length = b} := by
  ext y
  simp only [OMA.S_mo_499442.cantorCyl, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi : i.1 < (w ++ [b]).length := by simp
      have := h ⟨i.1, hi⟩
      simp [List.getElem_append_left i.2] at this; exact this
    · have := h ⟨w.length, by simp⟩
      simpa using this
  · rintro ⟨hw, hb⟩ i
    have hi : i.1 < w.length + 1 := by simpa using i.2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have := hw ⟨i.1, hlt⟩
      simpa [List.getElem_append_left hlt] using this
    · simpa [heq] using hb

private lemma forall_fin_congr {L₁ L₂ : List ℕ} (hL : L₁ = L₂) (x : ℕ → ℕ) :
    (∀ i : Fin L₁.length, x i.1 = L₁[i.1]) ↔ (∀ i : Fin L₂.length, x i.1 = L₂[i.1]) := by
  subst hL; rfl

private lemma baireToCantor_mem_cantorCyl_iff (w : List Bool) (x : ℕ → ℕ) :
    OMA.S_mo_499442.baireToCantor x ∈ OMA.S_mo_499442.cantorCyl w ↔
      (∀ i : Fin (parseCantor w).1.length, x i.1 = (parseCantor w).1[i.1]) ∧
        (parseCantor w).2 ≤ x (parseCantor w).1.length := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [parseCantor, OMA.S_mo_499442.cantorCyl]
  | append_singleton w b ih =>
    rw [cantorCyl_append_singleton, Set.mem_inter_iff, ih]
    set pref := (parseCantor w).1
    set tail := (parseCantor w).2
    have hlen_w : w.length = pref.foldl (fun s a => s + a + 1) 0 + tail := parseCantor_len w
    have hfold_eq : ∀ (hpref : ∀ i : Fin pref.length, x i.1 = pref[i.1]),
        pref.foldl (fun s a => s + a + 1) 0 = blockStart x pref.length := by
      intro hpref
      have hlist : pref = List.ofFn (fun i : Fin pref.length => x i.1) := by
        refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
        simpa using (hpref ⟨i, hi1⟩).symm
      rw [hlist, blockStart_eq_foldl]
      simp
    cases b
    · have hpc1 : (parseCantor (w ++ [false])).1 = pref ++ [tail] := by
        simp [parseCantor_append, parseCantorStep, pref, tail]
      have hpc2 : (parseCantor (w ++ [false])).2 = 0 := by
        simp [parseCantor_append, parseCantorStep]
      rw [forall_fin_congr hpc1 x, hpc1, hpc2]
      constructor
      · rintro ⟨⟨hpref, htail⟩, hbit⟩
        have hw_eq : w.length = blockStart x pref.length + tail := by
          rw [hlen_w, hfold_eq hpref]
        change OMA.S_mo_499442.baireToCantor x w.length = false at hbit
        rw [hw_eq, baireToCantor_blockStart] at hbit
        have htx : tail = x pref.length := by
          by_contra hne
          have hlt : tail < x pref.length := lt_of_le_of_ne htail hne
          have htrue := baireToCantorAux_lt x tail pref.length (x pref.length) hlt
          rw [htrue] at hbit
          exact Bool.false_ne_true hbit.symm
        refine ⟨fun i => ?_, Nat.zero_le _⟩
        have hi : i.1 < pref.length + 1 := by simpa using i.2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · simpa [List.getElem_append_left hlt] using hpref ⟨i.1, hlt⟩
        · simp [heq, htx]
      · rintro ⟨hpref', _⟩
        have hpref : ∀ i : Fin pref.length, x i.1 = pref[i.1] := fun i => by
          have hi : i.1 < (pref ++ [tail]).length := by simp
          have := hpref' ⟨i.1, hi⟩
          simpa [List.getElem_append_left i.2] using this
        have hlast : x pref.length = tail := by
          have hi : pref.length < (pref ++ [tail]).length := by simp
          have := hpref' ⟨pref.length, hi⟩
          simpa using this
        refine ⟨⟨hpref, hlast.ge⟩, ?_⟩
        change OMA.S_mo_499442.baireToCantor x w.length = false
        rw [hlen_w, hfold_eq hpref, baireToCantor_blockStart, hlast, baireToCantorAux_eq]
    · have hpc1 : (parseCantor (w ++ [true])).1 = pref := by
        simp [parseCantor_append, parseCantorStep, pref]
      have hpc2 : (parseCantor (w ++ [true])).2 = tail + 1 := by
        simp [parseCantor_append, parseCantorStep, tail]
      rw [forall_fin_congr hpc1 x, hpc1, hpc2]
      constructor
      · rintro ⟨⟨hpref, htail⟩, hbit⟩
        refine ⟨hpref, ?_⟩
        change OMA.S_mo_499442.baireToCantor x w.length = true at hbit
        rw [hlen_w, hfold_eq hpref, baireToCantor_blockStart] at hbit
        by_contra hnot
        have heq : tail = x pref.length := le_antisymm htail (by omega)
        rw [heq, baireToCantorAux_eq] at hbit
        exact Bool.false_ne_true hbit
      · rintro ⟨hpref, htail1⟩
        refine ⟨⟨hpref, Nat.le_of_succ_le htail1⟩, ?_⟩
        change OMA.S_mo_499442.baireToCantor x w.length = true
        rw [hlen_w, hfold_eq hpref, baireToCantor_blockStart]
        exact baireToCantorAux_lt x tail pref.length (x pref.length) htail1

private lemma computable_parseCantor : Computable parseCantor := by
  have hstep : Primrec₂ parseCantorStep := by
    have h1 : Primrec (fun p : (List ℕ × ℕ) × Bool =>
        cond p.2 (p.1.1, p.1.2 + 1) (p.1.1 ++ [p.1.2], 0)) := by
      refine Primrec.cond (Primrec.snd (α := List ℕ × ℕ) (β := Bool)) ?_ ?_
      · exact Primrec.pair
          ((Primrec.fst (α := List ℕ) (β := ℕ)).comp (Primrec.fst (α := List ℕ × ℕ) (β := Bool)))
          (Primrec.succ.comp ((Primrec.snd (α := List ℕ) (β := ℕ)).comp (Primrec.fst (α := List ℕ × ℕ) (β := Bool))))
      · exact Primrec.pair
          (Primrec.list_append.comp
            ((Primrec.fst (α := List ℕ) (β := ℕ)).comp (Primrec.fst (α := List ℕ × ℕ) (β := Bool)))
            (Primrec.list_cons.comp
              ((Primrec.snd (α := List ℕ) (β := ℕ)).comp (Primrec.fst (α := List ℕ × ℕ) (β := Bool)))
              (Primrec.const (α := (List ℕ × ℕ) × Bool) [])))
          (Primrec.const (α := (List ℕ × ℕ) × Bool) 0)
    refine Primrec.of_eq h1 (fun p => ?_)
    rcases p with ⟨⟨acc, cur⟩, b⟩
    cases b <;> rfl
  have hstep' : Primrec₂ (fun (_ : List Bool) (p : (List ℕ × ℕ) × Bool) => parseCantorStep p.1 p.2) :=
    hstep.comp (Primrec.fst.comp (Primrec.snd (α := List Bool) (β := (List ℕ × ℕ) × Bool)))
      (Primrec.snd.comp (Primrec.snd (α := List Bool) (β := (List ℕ × ℕ) × Bool)))
  exact (Primrec.list_foldl (α := List Bool) (β := Bool) (σ := List ℕ × ℕ)
    (Primrec.id (α := List Bool)) (Primrec.const (α := List Bool) ([], 0)) hstep').to_comp

private lemma baireToCantor_pullback :
    ∃ pull : List Bool × ℕ → Option (List ℕ),
      Computable pull ∧
      ∀ w, OMA.S_mo_499442.baireToCantor ⁻¹' OMA.S_mo_499442.cantorCyl w =
        ⋃ k : ℕ, match pull (w, k) with | some u => OMA.S_mo_499442.baireCyl u | none => ∅ := by
  let pull : List Bool × ℕ → Option (List ℕ) := fun p =>
    some ((parseCantor p.1).1 ++ [(parseCantor p.1).2 + p.2])
  have hpull : Computable pull := by
    refine Computable.option_some.comp ?_
    have hpc : Computable (fun p : List Bool × ℕ => parseCantor p.1) :=
      computable_parseCantor.comp Computable.fst
    refine Computable.list_concat.comp (Computable.fst.comp hpc) ?_
    exact Primrec.nat_add.to_comp.comp (Computable.snd.comp hpc) (Computable.snd (α := List Bool) (β := ℕ))
  refine ⟨pull, hpull, fun w => ?_⟩
  ext x
  simp only [Set.mem_preimage, baireToCantor_mem_cantorCyl_iff, Set.mem_iUnion, pull,
    OMA.S_mo_499442.baireCyl]
  constructor
  · rintro ⟨hpref, htail⟩
    refine ⟨x (parseCantor w).1.length - (parseCantor w).2, fun i => ?_⟩
    have hi : i.1 < (parseCantor w).1.length + 1 := by simpa using i.2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · simpa [List.getElem_append_left hlt] using hpref ⟨i.1, hlt⟩
    · simp only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      omega
  · rintro ⟨j, hj⟩
    refine ⟨fun i => ?_, ?_⟩
    · have hi : i.1 < ((parseCantor w).1 ++ [(parseCantor w).2 + j]).length := by
        simp [Nat.lt_succ_of_lt i.2]
      have := hj ⟨i.1, hi⟩
      simpa [List.getElem_append_left i.2] using this
    · have hlen : (parseCantor w).1.length < ((parseCantor w).1 ++ [(parseCantor w).2 + j]).length := by
        simp
      have := hj ⟨(parseCantor w).1.length, hlen⟩
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at this
      omega

private def sumTailAux (q : List ℕ × ℕ → ℕ) (p : List ℕ × ℕ) (K : ℕ) : ℕ :=
  Nat.rec 0 (fun j acc => acc + q (p.1 ++ [j], K)) p.2

private def baireToCantorQOut (q : List ℕ × ℕ → ℕ) (p : List Bool × ℕ) : ℕ :=
  let pc := parseCantor p.1
  let K := p.2 + pc.2 + 2
  let raw := q (pc.1, K) - sumTailAux q pc K
  (raw + 2 ^ (pc.2 + 1)) / 2 ^ (pc.2 + 2)

private lemma baireToCantorQOut_computable
    (O : Set (ℕ →. ℕ)) (q : List ℕ × ℕ → ℕ) (hq_comp : ComputableIn O q) :
    ComputableIn O (baireToCantorQOut q) := by
  have hadd_c : Computable (fun q : ℕ × ℕ => q.1 + q.2) := Primrec.nat_add.to_comp
  have hsub_c : Computable (fun q : ℕ × ℕ => q.1 - q.2) := Primrec.nat_sub.to_comp
  have hdiv_c : Computable (fun q : ℕ × ℕ => q.1 / q.2) := Primrec.nat_div.to_comp
  have hsum_comp : ComputableIn O (fun p : (List ℕ × ℕ) × ℕ => sumTailAux q p.1 p.2) := by
    have hq_arg : Computable (fun t : ((List ℕ × ℕ) × ℕ) × ℕ × ℕ => (t.1.1.1 ++ [t.2.1], t.1.2)) :=
      Computable.pair
        (Computable.list_concat.comp
          ((Computable.fst (α := List ℕ) (β := ℕ)).comp
            ((Computable.fst (α := List ℕ × ℕ) (β := ℕ)).comp
              (Computable.fst (α := (List ℕ × ℕ) × ℕ) (β := ℕ × ℕ))))
          ((Computable.fst (α := ℕ) (β := ℕ)).comp
            (Computable.snd (α := (List ℕ × ℕ) × ℕ) (β := ℕ × ℕ))))
        ((Computable.snd (α := List ℕ × ℕ) (β := ℕ)).comp
          (Computable.fst (α := (List ℕ × ℕ) × ℕ) (β := ℕ × ℕ)))
    have hsnd_sum : Computable (fun t : ((List ℕ × ℕ) × ℕ) × ℕ × ℕ => t.2.2) :=
      (Computable.snd (α := ℕ) (β := ℕ)).comp (Computable.snd (α := (List ℕ × ℕ) × ℕ) (β := ℕ × ℕ))
    have hq_t := computableIn_comp hq_comp hq_arg.computableIn
    have hpair_t := computableIn_pair hsnd_sum.computableIn hq_t
    have hstep_sum := computableIn_comp hadd_c.computableIn hpair_t
    exact computableIn_nat_rec
      ((Computable.snd (α := List ℕ) (β := ℕ)).comp (Computable.fst (α := List ℕ × ℕ) (β := ℕ))).computableIn
      (Computable.const (α := (List ℕ × ℕ) × ℕ) (0 : ℕ)).computableIn
      hstep_sum
  have hpow : Computable (fun k : ℕ => (2 : ℕ) ^ k) := computable_pow2
  have hpc : Computable (fun p : List Bool × ℕ => parseCantor p.1) :=
    computable_parseCantor.comp Computable.fst
  have hK : Computable (fun p : List Bool × ℕ => p.2 + (parseCantor p.1).2 + 2) :=
    Computable.succ.comp (Computable.succ.comp (Primrec.nat_add.to_comp.comp
      (Computable.snd (α := List Bool) (β := ℕ)) (Computable.snd.comp hpc)))
  have hq1 := computableIn_comp hq_comp (computableIn_pair (Computable.fst.comp hpc).computableIn hK.computableIn)
  have hq2 := computableIn_comp hsum_comp (computableIn_pair hpc.computableIn hK.computableIn)
  have hraw := computableIn_comp hsub_c.computableIn (computableIn_pair hq1 hq2)
  have hD1 := hpow.comp (Computable.succ.comp (Computable.snd.comp hpc))
  have hD2 := hpow.comp (Computable.succ.comp (Computable.succ.comp (Computable.snd.comp hpc)))
  have hnum := computableIn_comp hadd_c.computableIn (computableIn_pair hraw hD1.computableIn)
  refine computableIn_of_eq (computableIn_comp hdiv_c.computableIn (computableIn_pair hnum hD2.computableIn)) (fun p => ?_)
  rfl

private lemma baireToCantor_computable_measure
    (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ] (O : Set (ℕ →. ℕ))
    (hcomp : OMA.S_mo_499442.IsComputableMeasure OMA.S_mo_499442.baireCyl O μ) :
    OMA.S_mo_499442.IsComputableMeasure OMA.S_mo_499442.cantorCyl O
      (Measure.map OMA.S_mo_499442.baireToCantor μ) := by
  rcases hcomp with ⟨q, hq_comp, hq_approx⟩
  let sumTail : List ℕ × ℕ → ℕ → ℕ := sumTailAux q
  let q_out : List Bool × ℕ → ℕ := baireToCantorQOut q
  refine ⟨q_out, baireToCantorQOut_computable O q hq_comp, fun w k => ?_⟩
  set pc := parseCantor w
  set pref := pc.1
  set tail := pc.2
  set K := k + tail + 2
  have hsum_eq : ∀ n, ((Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + q (pref ++ [j], K)) n : ℕ) : ℝ) =
      ∑ j ∈ Finset.range n, (q (pref ++ [j], K) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      push_cast
      rfl
  have hsum_tail : (sumTail pc K : ℝ) = ∑ j ∈ Finset.range tail, (q (pref ++ [j], K) : ℝ) :=
    by simpa [sumTail, sumTailAux] using hsum_eq tail
  have hpreimage : OMA.S_mo_499442.baireToCantor ⁻¹' OMA.S_mo_499442.cantorCyl w =
      OMA.S_mo_499442.baireCyl pref \ ⋃ j ∈ Finset.range tail, OMA.S_mo_499442.baireCyl (pref ++ [j]) := by
    ext x
    simp only [Set.mem_preimage, baireToCantor_mem_cantorCyl_iff, Set.mem_sdiff,
      OMA.S_mo_499442.baireCyl, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      not_exists]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj hmem => ?_⟩
      have := hmem ⟨pref.length, by simp⟩
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at this
      simp only [pc, pref, tail] at *
      omega
    · rintro ⟨h1, hnot⟩
      refine ⟨h1, ?_⟩
      by_contra hlt
      have hlt' : x pref.length < tail := Nat.lt_of_not_le hlt
      refine hnot (x pref.length) hlt' (fun i => ?_)
      have hi_len : i.1 < pref.length + 1 := by simpa using i.2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi_len with hi | heq
      · simpa [List.getElem_append_left hi] using h1 ⟨i.1, hi⟩
      · simp [heq]
  have hsub_union : (⋃ j ∈ Finset.range tail, OMA.S_mo_499442.baireCyl (pref ++ [j])) ⊆
      OMA.S_mo_499442.baireCyl pref := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_range] at hx
    rcases hx with ⟨j, _, hj⟩
    intro i
    have := hj ⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩
    simpa [List.getElem_append_left i.2] using this
  have hdisj : (Finset.range tail : Set ℕ).PairwiseDisjoint
      (fun j => OMA.S_mo_499442.baireCyl (pref ++ [j])) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 := hx₁ ⟨pref.length, by simp⟩
    have h2 := hx₂ ⟨pref.length, by simp⟩
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at h1 h2
    exact hne (h1.symm.trans h2)
  have hunion_meas : μ (⋃ j ∈ Finset.range tail, OMA.S_mo_499442.baireCyl (pref ++ [j])) =
      ∑ j ∈ Finset.range tail, μ (OMA.S_mo_499442.baireCyl (pref ++ [j])) :=
    measure_biUnion_finset hdisj (fun j _ => measurableSet_baireCyl _)
  have hmap_real : (Measure.map OMA.S_mo_499442.baireToCantor μ (OMA.S_mo_499442.cantorCyl w)).toReal =
      (μ (OMA.S_mo_499442.baireCyl pref)).toReal -
        ∑ j ∈ Finset.range tail, (μ (OMA.S_mo_499442.baireCyl (pref ++ [j]))).toReal := by
    rw [Measure.map_apply measurable_baireToCantor (measurableSet_cantorCyl w), hpreimage]
    rw [measure_sdiff hsub_union (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_baireCyl _).nullMeasurableSet
      (measure_ne_top μ _)]
    rw [ENNReal.toReal_sub_of_le (measure_mono hsub_union) (measure_ne_top μ _), hunion_meas]
    rw [ENNReal.toReal_sum (fun j _ => measure_ne_top μ _)]
  set T : ℝ := (Measure.map OMA.S_mo_499442.baireToCantor μ (OMA.S_mo_499442.cantorCyl w)).toReal
  have hT_nonneg : 0 ≤ T := ENNReal.toReal_nonneg
  set A_nat : ℕ := q (pref, K)
  set B_nat : ℕ := sumTail pc K
  set raw : ℕ := A_nat - B_nat
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hA_err : |(A_nat : ℝ) / (2 : ℝ) ^ K - (μ (OMA.S_mo_499442.baireCyl pref)).toReal| ≤ (2⁻¹ : ℝ) ^ K :=
    hq_approx pref K
  have hB_err : |(B_nat : ℝ) / (2 : ℝ) ^ K -
      ∑ j ∈ Finset.range tail, (μ (OMA.S_mo_499442.baireCyl (pref ++ [j]))).toReal| ≤
      (tail : ℝ) * (2⁻¹ : ℝ) ^ K := by
    have hB_div : (B_nat : ℝ) / (2 : ℝ) ^ K =
        ∑ j ∈ Finset.range tail, (q (pref ++ [j], K) : ℝ) / (2 : ℝ) ^ K := by
      rw [hsum_tail, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← div_eq_mul_inv]
    rw [hB_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range tail, |(q (pref ++ [j], K) : ℝ) / (2 : ℝ) ^ K -
          (μ (OMA.S_mo_499442.baireCyl (pref ++ [j]))).toReal|
        ≤ ∑ _j ∈ Finset.range tail, (2⁻¹ : ℝ) ^ K := Finset.sum_le_sum (fun j _ => hq_approx (pref ++ [j]) K)
      _ = (tail : ℝ) * (2⁻¹ : ℝ) ^ K := by simp
  have hraw_err : |(raw : ℝ) / (2 : ℝ) ^ K - T| ≤ ((tail : ℝ) + 1) * (2⁻¹ : ℝ) ^ K := by
    by_cases hle : B_nat ≤ A_nat
    · have hcast : (raw : ℝ) = (A_nat : ℝ) - (B_nat : ℝ) := by
        simp only [raw]; rw [Nat.cast_sub hle]
      rw [hcast, sub_div, hmap_real]
      have hsub : ((A_nat : ℝ) / (2 : ℝ) ^ K - (B_nat : ℝ) / (2 : ℝ) ^ K) -
          ((μ (OMA.S_mo_499442.baireCyl pref)).toReal -
            ∑ j ∈ Finset.range tail, (μ (OMA.S_mo_499442.baireCyl (pref ++ [j]))).toReal) =
          ((A_nat : ℝ) / (2 : ℝ) ^ K - (μ (OMA.S_mo_499442.baireCyl pref)).toReal) -
          ((B_nat : ℝ) / (2 : ℝ) ^ K -
            ∑ j ∈ Finset.range tail, (μ (OMA.S_mo_499442.baireCyl (pref ++ [j]))).toReal) := by ring
      rw [hsub]
      calc |((A_nat : ℝ) / (2 : ℝ) ^ K - (μ (OMA.S_mo_499442.baireCyl pref)).toReal) -
            ((B_nat : ℝ) / (2 : ℝ) ^ K -
              ∑ j ∈ Finset.range tail, (μ (OMA.S_mo_499442.baireCyl (pref ++ [j]))).toReal)|
          ≤ |(A_nat : ℝ) / (2 : ℝ) ^ K - (μ (OMA.S_mo_499442.baireCyl pref)).toReal| +
            |(B_nat : ℝ) / (2 : ℝ) ^ K -
              ∑ j ∈ Finset.range tail, (μ (OMA.S_mo_499442.baireCyl (pref ++ [j]))).toReal| := abs_sub _ _
        _ ≤ (2⁻¹ : ℝ) ^ K + (tail : ℝ) * (2⁻¹ : ℝ) ^ K := add_le_add hA_err hB_err
        _ = ((tail : ℝ) + 1) * (2⁻¹ : ℝ) ^ K := by rw [add_mul, one_mul, add_comm]
    · have hlt : A_nat < B_nat := Nat.lt_of_not_le hle
      have hraw0 : raw = 0 := Nat.sub_eq_zero_of_le hlt.le
      rw [hraw0]
      simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hT_nonneg]
      have h1 : (A_nat : ℝ) / (2 : ℝ) ^ K < (B_nat : ℝ) / (2 : ℝ) ^ K :=
        (div_lt_div_iff_of_pos_right h2K_pos).mpr (Nat.cast_lt.mpr hlt)
      have h2 := (abs_le.mp hA_err).1
      have h3 := (abs_le.mp hB_err).2
      rw [hmap_real]
      linarith
  have htail_pow : (tail : ℝ) + 1 ≤ (2 : ℝ) ^ (tail + 1) := by
    have hnat : tail + 1 ≤ 2 ^ (tail + 1) := by
      induction tail with
      | zero => norm_num
      | succ t ih =>
        have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by norm_num)
        calc t + 1 + 1 ≤ 2 ^ (t + 1) + 1 := Nat.add_le_add_right ih 1
          _ ≤ 2 ^ (t + 1) + 2 ^ (t + 1) := Nat.add_le_add_left this _
          _ = 2 ^ (t + 1 + 1) := by rw [pow_succ]; ring
    exact_mod_cast hnat
  have hraw_half : |(raw : ℝ) / (2 : ℝ) ^ K - T| ≤ (2⁻¹ : ℝ) ^ (k + 1) := by
    calc |(raw : ℝ) / (2 : ℝ) ^ K - T|
        ≤ ((tail : ℝ) + 1) * (2⁻¹ : ℝ) ^ K := hraw_err
      _ ≤ (2 : ℝ) ^ (tail + 1) * (2⁻¹ : ℝ) ^ K := by
          exact mul_le_mul_of_nonneg_right htail_pow (by positivity)
      _ = (2⁻¹ : ℝ) ^ (k + 1) := by
          simp only [K, inv_pow, pow_add]
          field_simp
  set D : ℕ := 2 ^ (tail + 2)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD_half : 2 * (2 ^ (tail + 1) : ℕ) = D := by
    simp [D, pow_succ]; ring
  have hround_err : |(q_out (w, k) : ℝ) / (2 : ℝ) ^ k - (raw : ℝ) / (2 : ℝ) ^ K| ≤ (2⁻¹ : ℝ) ^ (k + 1) := by
    have hq_def : q_out (w, k) = (raw + 2 ^ (tail + 1)) / D := rfl
    have hlo : q_out (w, k) * D ≤ raw + 2 ^ (tail + 1) := by
      rw [hq_def]; exact Nat.div_mul_le_self _ _
    have hhi : raw + 2 ^ (tail + 1) < (q_out (w, k) + 1) * D := by
      have hD_nat : 0 < D := Nat.pow_pos (by norm_num)
      rw [hq_def, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hD_nat
    have hlo_r : (q_out (w, k) : ℝ) * D ≤ (raw : ℝ) + (2 ^ (tail + 1) : ℕ) := by exact_mod_cast hlo
    have hhi_r : (raw : ℝ) + (2 ^ (tail + 1) : ℕ) < ((q_out (w, k) : ℝ) + 1) * D := by exact_mod_cast hhi
    have hD_r : (2 : ℝ) * (2 ^ (tail + 1) : ℕ) = (D : ℝ) := by exact_mod_cast hD_half
    have habs : |(q_out (w, k) : ℝ) * D - (raw : ℝ)| ≤ (2 ^ (tail + 1) : ℕ) := by
      rw [abs_le]
      constructor <;> linarith
    have h2K : (2 : ℝ) ^ K = (2 : ℝ) ^ k * D := by
      simp [K, D, pow_add, mul_assoc]; norm_num
    rw [h2K]
    have hdiv : (q_out (w, k) : ℝ) / (2 : ℝ) ^ k - (raw : ℝ) / ((2 : ℝ) ^ k * D) =
        ((q_out (w, k) : ℝ) * D - (raw : ℝ)) / ((2 : ℝ) ^ k * D) := by
      field_simp
    rw [hdiv, abs_div, abs_of_pos (mul_pos (by positivity) hD_pos)]
    calc |(q_out (w, k) : ℝ) * D - (raw : ℝ)| / ((2 : ℝ) ^ k * D)
        ≤ (2 ^ (tail + 1) : ℕ) / ((2 : ℝ) ^ k * D) := by
          exact div_le_div_of_nonneg_right habs (by positivity)
      _ = (2⁻¹ : ℝ) ^ (k + 1) := by
          rw [← hD_r]
          simp only [inv_pow, pow_succ]
          push_cast
          field_simp
  calc |(q_out (w, k) : ℝ) / (2 : ℝ) ^ k - T|
      = |((q_out (w, k) : ℝ) / (2 : ℝ) ^ k - (raw : ℝ) / (2 : ℝ) ^ K) +
          ((raw : ℝ) / (2 : ℝ) ^ K - T)| := by ring_nf
    _ ≤ |(q_out (w, k) : ℝ) / (2 : ℝ) ^ k - (raw : ℝ) / (2 : ℝ) ^ K| +
          |(raw : ℝ) / (2 : ℝ) ^ K - T| := abs_add_le _ _
    _ ≤ (2⁻¹ : ℝ) ^ (k + 1) + (2⁻¹ : ℝ) ^ (k + 1) := add_le_add hround_err hraw_half
    _ = (2⁻¹ : ℝ) ^ k := by rw [pow_succ]; ring

end BaireToCantor

section SigmaFiniteReduction

private lemma sigma_finite_to_prob (μ : Measure (ℕ → ℕ)) [SigmaFinite μ] (hμ : μ ≠ 0) :
    ∃ μ' : Measure (ℕ → ℕ),
      IsProbabilityMeasure μ' ∧ μ ≪ μ' ∧ μ' ≪ μ ∧ (∀ x, 0 < μ {x} ↔ 0 < μ' {x}) := by
  let A : ℕ → Set (ℕ → ℕ) := disjointed (spanningSets μ)
  have hA_meas : ∀ n, MeasurableSet (A n) := MeasurableSet.disjointed (measurableSet_spanningSets μ)
  have hA_disj : Pairwise (fun i j => Disjoint (A i) (A j)) := disjoint_disjointed (spanningSets μ)
  have hA_union : (⋃ n, A n) = Set.univ := by
    rw [iUnion_disjointed, iUnion_spanningSets]
  have hA_lt : ∀ n, μ (A n) < ⊤ := fun n =>
    lt_of_le_of_lt (measure_mono (disjointed_subset _ _)) (measure_spanningSets_lt_top μ n)
  let c : ℕ → ℝ≥0∞ := fun n => (2 : ℝ≥0∞)⁻¹ ^ (n + 1) / (μ (A n) + 1)
  have hc_pos : ∀ n, 0 < c n := fun n => by
    refine ENNReal.div_pos (pow_ne_zero _ (by simp)) ?_
    exact ENNReal.add_ne_top.mpr ⟨(hA_lt n).ne, by simp⟩
  have hc_top : ∀ n, c n ≠ ⊤ := fun n => by
    refine ENNReal.div_ne_top (ENNReal.pow_ne_top (by simp)) (by simp)
  let S : ℝ≥0∞ := ∑' n, c n * μ (A n)
  have hterm_le : ∀ n, c n * μ (A n) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := fun n => by
    have hle1 : μ (A n) / (μ (A n) + 1) ≤ 1 := ENNReal.div_le_of_le_mul (by simp)
    calc c n * μ (A n) = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μ (A n) / (μ (A n) + 1)) := by
          simp only [c, div_eq_mul_inv, mul_assoc, mul_comm (μ (A n))]
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := mul_one _
  have hS_lt_top : S < ⊤ := by
    calc S ≤ ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := ENNReal.tsum_le_tsum hterm_le
      _ = 1 := by
          rw [ENNReal.tsum_geometric_add_one]
          have h12 : (1 - (2 : ℝ≥0∞)⁻¹) = 2⁻¹ :=
            ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm
          rw [h12, inv_inv]
          exact ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
      _ < ⊤ := by simp
  have hμ_univ_pos : 0 < μ Set.univ := by
    rw [pos_iff_ne_zero]
    intro h0
    exact hμ (Measure.measure_univ_eq_zero.mp h0)
  have hS_pos : 0 < S := by
    have hsum_univ : μ Set.univ = ∑' n, μ (A n) := by
      rw [← hA_union, measure_iUnion hA_disj hA_meas]
    rw [hsum_univ] at hμ_univ_pos
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, μ (A n₀) ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hμ_univ_pos
    have hterm_pos : 0 < c n₀ * μ (A n₀) := ENNReal.mul_pos (hc_pos n₀).ne' hn₀
    exact lt_of_lt_of_le hterm_pos (ENNReal.le_tsum n₀)
  let μ' : Measure (ℕ → ℕ) := Measure.sum (fun n => (S⁻¹ * c n) • μ.restrict (A n))
  have hμ'_univ : μ' Set.univ = 1 := by
    simp only [μ', Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    simp only [mul_assoc]
    rw [ENNReal.tsum_mul_left]
    simp only [S]
    exact ENNReal.inv_mul_cancel hS_pos.ne' hS_lt_top.ne
  have : IsProbabilityMeasure μ' := ⟨hμ'_univ⟩
  have hll1 : μ ≪ μ' := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    have hsum0 : ∑' n, (S⁻¹ * c n) * μ (s ∩ A n) = 0 := by
      simpa [μ', Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply hs] using hs0
    have hterm0 : ∀ n, μ (s ∩ A n) = 0 := fun n => by
      have hn := (ENNReal.tsum_eq_zero.mp hsum0) n
      rcases mul_eq_zero.mp hn with hw | hμ0
      · exfalso
        have hw_pos : 0 < S⁻¹ * c n :=
          ENNReal.mul_pos (ENNReal.inv_pos.mpr hS_lt_top.ne).ne' (hc_pos n).ne'
        exact hw_pos.ne' hw
      · exact hμ0
    have hs_eq : s = ⋃ n, s ∩ A n := by
      rw [← Set.inter_iUnion, hA_union, Set.inter_univ]
    rw [hs_eq]
    exact measure_iUnion_null hterm0
  have hll2 : μ' ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    simp only [μ', Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hs]
    rw [ENNReal.tsum_eq_zero]
    intro n
    have h0 : μ (s ∩ A n) = 0 := measure_mono_null Set.inter_subset_left hs0
    simp [h0]
  refine ⟨μ', inferInstance, hll1, hll2, fun x => ?_⟩
  constructor
  · intro hx
    rw [pos_iff_ne_zero] at hx ⊢
    intro h0
    exact hx (hll1 h0)
  · intro hx
    rw [pos_iff_ne_zero] at hx ⊢
    intro h0
    exact hx (hll2 h0)

end SigmaFiniteReduction

end OMA.P_mo_499442

open OMA.P_mo_499442 MeasureTheory Computability in
theorem OMA.solution : type_of% @OMA.S_mo_499442.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun μ O x hx => atom_ml_random OMA.S_mo_499442.cantorCyl O μ x hx
  · exact fun μ O x hx => atom_ml_random OMA.S_mo_499442.baireCyl O μ x hx
  · exact fun μ _ x hcomp hx => atom_computable_of_computable_prob μ x hcomp hx
  · intro x O
    refine ⟨atom_ml_random OMA.S_mo_499442.cantorCyl O (Measure.dirac x) x (by simp), ?_⟩
    exact dirac_cantor_computable x
  · intro x O
    refine ⟨atom_ml_random OMA.S_mo_499442.baireCyl O (Measure.dirac x) x (by simp), ?_⟩
    exact dirac_baire_computable x
  · intro μ _ x
    exact measure_singleton x
  · exact pushforward_ml_random
  · exact baireToCantor_injective
  · exact measurable_baireToCantor
  · exact baireToCantor_turing_equiv
  · intro μ O x hx
    rcases baireToCantor_pullback with ⟨pull, hpull_comp, hpull_eq⟩
    exact pushforward_ml_random OMA.S_mo_499442.baireToCantor μ O measurable_baireToCantor
      ⟨pull, hpull_comp.computableIn, hpull_eq⟩ x hx
  · exact fun μ _ O hcomp => baireToCantor_computable_measure μ O hcomp
  · exact fun μ _ hμ => sigma_finite_to_prob μ hμ