import OMAStatements.S_mo_336896

open OMA.S_mo_336896

theorem OMA.solution : type_of% @OMA.S_mo_336896.main := by
  classical
  intro T _ _ hher ⟨ch, hch, hwin⟩
  let play : ℕ → Reply := WellFounded.fix Nat.lt_wfRel.wf fun n f =>
    let s := ch n fun i => f i.1 i.2
    ⟨s, s.2.nonempty.some⟩
  have hplay : LegalPlay ch play := fun n => by
    change (play n).subsequence.1 ⊆ _ ∧ (play n).point ∈ _
    dsimp only [play]
    rw [WellFounded.fix_eq]
    exact ⟨Set.Subset.rfl, Classical.choose_spec _⟩
  let l : ℕ → ℕ+ := fun n => (play n).point
  have hl : StrictMono l := strictMono_nat_of_lt_succ fun n =>
    (hch n (fun i => play i.1) (fun i => hplay i.1)).2 _ (hplay (n + 1)).2
  obtain ⟨m, hm, hT⟩ := hwin play hplay
  let ch2 : SubsequenceStrategy
    | 0, _ => ⟨Set.range l, Set.infinite_range_of_injective hl.injective⟩
    | n + 1, h =>
      ⟨(h (Fin.last n)).subsequence.1 \ Set.Iic (h (Fin.last n)).point,
        (h (Fin.last n)).subsequence.2.sdiff (Set.finite_Iic _)⟩
  have hch2 : LegalStrategy ch2 := fun _ _ _ => ⟨fun _ h => h.1, fun _ h => lt_of_not_ge h.2⟩
  refine ⟨ch2, fun n h => m (Function.invFun l (h (Fin.last n)).point), hch2, fun r hr => ?_⟩
  have hsub : ∀ n, (ch2 n fun i => r i.1).1 ⊆ Set.range l :=
    Nat.rec Set.Subset.rfl fun n ih _ hx => ih ((hr n).1 hx.1)
  let sel : ℕ → ℕ := fun n => Function.invFun l (r n).point
  have hsel : ∀ n, l (sel n) = (r n).point := fun n => Function.invFun_eq (hsub n (hr n).2)
  have hsm : StrictMono sel := strictMono_nat_of_lt_succ fun n =>
    hl.lt_iff_lt.mp <| by
      rw [hsel, hsel]
      exact (hch2 n (fun i => r i.1) (fun i => hr i.1)).2 _ (hr (n + 1)).2
  refine ⟨hm.comp hsm, fun n hn => ?_⟩
  let e : Fin n ↪o Fin (sel (n - 1) + 1) := OrderEmbedding.ofStrictMono
    (fun i => ⟨sel i.1, Nat.lt_succ_of_le (hsm.monotone (by omega))⟩) (fun _ _ h => hsm h)
  have hshort : T n (fun j => l (sel j.1)) (fun j => m (sel j.1)) :=
    hher (fun j => l j.1) (fun j => m j.1) e hn (hT _ (Nat.succ_pos _))
  simpa only [Fin.val_last, hsel, sel] using hshort
