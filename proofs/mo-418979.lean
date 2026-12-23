import OMAStatements.S_mo_418979

open OMA.S_mo_418979
open ZFSet Cardinal Ordinal Order

namespace OMA.P_mo_418979

lemma omega_subset_inductive {A : ZFSet.{0}} (h0 : ∅ ∈ A)
    (hs : ∀ x ∈ A, insert x x ∈ A) : ZFSet.omega ⊆ A := by
  have hn (n : ℕ) : ZFSet.mk (PSet.ofNat n) ∈ A := by
    induction n with
    | zero => exact h0
    | succ n ih => exact hs _ ih
  intro x
  induction x using Quotient.inductionOn with
  | _ x =>
    change x ∈ PSet.omega → ZFSet.mk x ∈ A
    rintro ⟨⟨n⟩, h⟩
    exact (ZFSet.sound h) ▸ hn n

lemma card_lt_cof_of_replacement {α : Ordinal.{0}} {a : ZFSet.{0}} (ha : a ∈ V_ α)
    (h : ∀ a ∈ V_ α, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ α) →
      ∃ Y ∈ V_ α, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y) : a.card < α.cof := by
  classical
  by_contra! he
  obtain ⟨ι, f, hf, hc⟩ := exists_lsub_cof α
  have he' : Cardinal.lift.{1} (#ι) ≤ Cardinal.lift.{0} (#a) := by
    rw [hc, cardinalMk_coe_sort, Cardinal.lift_id']
    exact Cardinal.lift_le.2 he
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.1 he'
  have hi : ∀ i, f i < α := fun i => hf ▸ lt_lsub f i
  have hι : Nonempty ι := by
    by_contra hn
    haveI : IsEmpty ι := not_nonempty_iff.mp hn
    have : α = 0 := by rw [← hf, lsub]; simp
    simp [this] at ha
  letI : Nonempty ι := hι
  let F (x : ZFSet.{0}) := if hx : x ∈ a then V_ (f (Function.invFun e ⟨x, hx⟩)) else ∅
  obtain ⟨Y, hY, hm⟩ := h a ha F (by
    intro x hx
    simpa [F, hx, vonNeumann_mem_vonNeumann_iff] using hi (Function.invFun e ⟨x, hx⟩))
  have hh : ∀ i, V_ (f i) ∈ Y := by
    intro i
    refine (hm _).2 ⟨e i, (e i).2, ?_⟩
    simp [F, (e i).2, Function.leftInverse_invFun e.injective i]
  apply (mem_vonNeumann.1 hY).not_ge
  rw [← hf]
  exact lsub_le fun i => by simpa using rank_lt_of_mem (hh i)

end OMA.P_mo_418979

open OMA.P_mo_418979

theorem OMA.solution : type_of% @OMA.S_mo_418979.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro M ht hs hr hi hf
    have hsep {B C : ZFSet.{0}} (hB : B ∈ M) (hCB : C ⊆ B) : C ∈ M := by
      convert hs B hB (· ∈ C) using 1
      ext z
      exact (mem_sep.trans ⟨And.right, fun hz => ⟨subset_def.1 hCB hz, hz⟩⟩).symm
    obtain ⟨α, hα, h0, hn⟩ := hi
    have hpair : ∀ a ∈ M, ∀ b ∈ M, ({a, b} : ZFSet.{0}) ∈ M := by
      intro a ha b hb
      obtain ⟨γ, hγ, hg⟩ := hr {a, b} (by simpa using And.intro ha hb)
      apply hsep hγ
      intro x hx
      exact hg x (by simpa [ZFSet.mem_pair] using hx)
    have hUnion : ∀ A ∈ M, ⋃₀ A ∈ M := by
      intro A hA
      obtain ⟨γ, hγ, hg⟩ := hr {A} (by simpa)
      apply hsep hγ
      exact subset_vonNeumann.2 ((rank_sUnion_le A).trans (mem_vonNeumann.1 (hg A (by simp))).le)
    have hImage : ∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
        ∃ Y ∈ M, ∀ y, y ∈ Y ↔ ∃ x ∈ A, F x = y := by
      intro A hA F hF
      obtain ⟨γ, hγ, hg⟩ := hf A hA F hF
      exact ⟨(V_ γ).sep (fun y => ∃ x ∈ A, F x = y), hs _ hγ _, fun y =>
        mem_sep.trans ⟨And.right, fun ⟨x, hx, he⟩ => ⟨he ▸ hg x hx, x, hx, he⟩⟩⟩
    refine ⟨ht _ hα _ h0, hpair, hUnion, ?_, hsep hα (omega_subset_inductive h0 hn), hImage, ?_⟩
    · intro A hA
      obtain ⟨γ, hγ, hg⟩ := hr {A} (by simpa)
      apply hsep hγ
      intro x hx
      exact mem_vonNeumann_of_subset (mem_powerset.1 hx) (hg A (by simp))
    · intro A hA h
      let y (x : ZFSet.{0}) := if hx : x ∈ A then (h x hx).choose else ∅
      have hy (x : ZFSet.{0}) (hx : x ∈ A) : y x ∈ x := by
        simpa [y, hx] using (h x hx).choose_spec
      obtain ⟨G, hG, hm⟩ := hImage A hA (fun x => ZFSet.pair x (y x)) (by
        intro x hx
        have hx' := ht A hA x hx
        have hy' := ht x hx' _ (hy x hx)
        simpa only [ZFSet.pair, pair_eq_singleton] using
          hpair _ (hpair x hx' x hx') _ (hpair x hx' _ hy'))
      refine ⟨G, hG, fun x hx => ⟨y x, hy x hx, (hm _).2 ⟨x, hx, rfl⟩, ?_⟩⟩
      intro z hz
      obtain ⟨a, _, ha⟩ := (hm _).1 hz
      obtain ⟨rfl, he⟩ := pair_inj.1 ha
      exact he.symm
  · intro β S f g
    let base := max β (⨆ x : S, succ (rank x.val))
    let step (o : Ordinal.{0}) := max o (max
      (⨆ p : ℕ × ↥(V_ o), succ (rank (f p.1 p.2.val)))
      (⨆ p : ℕ × ↥(V_ o) × ↥(V_ o), succ (rank (g p.1 p.2.1.val p.2.2.val))))
    let seq : ℕ → Ordinal.{0} := fun n => Nat.rec base (fun _ o => step o) n
    have hm : Monotone seq := monotone_nat_of_le_succ fun n => le_max_left _ _
    refine ⟨⨆ n, seq n, (le_max_left _ _).trans (Ordinal.le_iSup seq 0), ?_, ?_, ?_⟩
    · intro x hx
      apply mem_vonNeumann.2
      calc
        rank x < succ (rank x) := lt_succ _
        _ ≤ ⨆ t : S, succ (rank t.val) :=
          Ordinal.le_iSup (fun t : S => succ (rank t.val)) ⟨x, hx⟩
        _ ≤ seq 0 := le_max_right _ _
        _ ≤ ⨆ i, seq i := Ordinal.le_iSup seq 0
    · intro n x hx
      obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 (mem_vonNeumann.1 hx)
      have hx' : x ∈ V_ (seq i) := mem_vonNeumann.2 hi
      apply mem_vonNeumann.2
      calc
        rank (f n x) < succ (rank (f n x)) := lt_succ _
        _ ≤ ⨆ p : ℕ × ↥(V_ (seq i)), succ (rank (f p.1 p.2.val)) :=
          Ordinal.le_iSup (fun p : ℕ × ↥(V_ (seq i)) => succ (rank (f p.1 p.2.val))) (n, ⟨x, hx'⟩)
        _ ≤ seq (i + 1) := (le_max_left _ _).trans (le_max_right _ _)
        _ ≤ ⨆ j, seq j := Ordinal.le_iSup seq (i + 1)
    · intro n x hx y hy
      obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 (mem_vonNeumann.1 hx)
      obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.1 (mem_vonNeumann.1 hy)
      let k := max i j
      have hx' : x ∈ V_ (seq k) := mem_vonNeumann.2 (hi.trans_le (hm (le_max_left _ _)))
      have hy' : y ∈ V_ (seq k) := mem_vonNeumann.2 (hj.trans_le (hm (le_max_right _ _)))
      let r (p : ℕ × ↥(V_ (seq k)) × ↥(V_ (seq k))) := succ (rank (g p.1 p.2.1.val p.2.2.val))
      apply mem_vonNeumann.2
      calc
        rank (g n x y) < succ (rank (g n x y)) := lt_succ _
        _ ≤ ⨆ p, r p := Ordinal.le_iSup r (n, ⟨x, hx'⟩, ⟨y, hy'⟩)
        _ ≤ seq (k + 1) := (le_max_right _ _).trans (le_max_right _ _)
        _ ≤ ⨆ j, seq j := Ordinal.le_iSup seq (k + 1)
  · intro α hα
    constructor
    · rintro ⟨hp, hr⟩
      have hc (b : Ordinal.{0}) (hb : b < α) : preBeth b < α.cof := by
        rw [← card_vonNeumann]
        exact card_lt_cof_of_replacement (vonNeumann_mem_of_lt hb) hr
      have he : α = α.cof.ord := (ord_cof_le α).antisymm' (le_of_not_gt fun hh =>
        (hc _ hh).not_ge (le_preBeth_ord _))
      have hω : ℵ₀ < α.cof := by rwa [he, omega0_lt_ord] at hα
      refine ⟨α.cof, hω, ⟨hω.le, ?_⟩, ?_, he⟩
      · rw [← he]
      · refine ⟨hω.ne_bot, fun c hc' => ?_⟩
        have hb : c.ord < α := he ▸ ord_lt_ord.2 hc'
        have hs : succ c.ord < α := by
          simpa [mem_vonNeumann, rank_powerset] using hp _ (vonNeumann_mem_of_lt hb)
        exact (power_le_power_left two_ne_zero (le_preBeth_ord c)).trans_lt
          (by simpa [preBeth_succ] using hc _ hs)
    · rintro ⟨κ, hω, hreg, hlim, rfl⟩
      have hI : κ.IsInaccessible := isInaccessible_def.2 ⟨hω, hreg, hlim⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_vonNeumann, rank_powerset]
        exact (isSuccLimit_ord hω.le).succ_lt (mem_vonNeumann.1 hx)
      · intro a ha F hf
        refine ⟨ZFSet.range (fun x : a => F x.val), ?_, fun y => ?_⟩
        · rw [mem_vonNeumann, rank_range]
          have hc : a.card < κ := by
            exact (card_mono (subset_vonNeumann_self a)).trans_lt (by
              rw [card_vonNeumann, ← hI.preBeth_ord]
              exact preBeth_strictMono (mem_vonNeumann.1 ha))
          simp only [succ_eq_add_one]
          apply lift_iSup_add_one_lt_of_lt_cof
          · rwa [Cardinal.lift_id', ← lift_cof, hreg.cof_ord, cardinalMk_coe_sort, Cardinal.lift_lt]
          · exact fun x => mem_vonNeumann.1 (hf x.val x.property)
        · exact mem_range.trans ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩,
            fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩⟩
