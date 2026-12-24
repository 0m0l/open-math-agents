import OMAStatements.S_mo_498813

section
open Classical

private def lexLt (x y : ℕ → Bool) : Prop :=
  ∃ n : ℕ, (∀ k < n, x k = y k) ∧ x n = false ∧ y n = true

private lemma lexLt_irrefl (x : ℕ → Bool) : ¬ lexLt x x := by
  rintro ⟨n, _, h1, h2⟩
  rw [h1] at h2
  exact Bool.noConfusion h2

private lemma lexLt_asymm {x y : ℕ → Bool} (h1 : lexLt x y) (h2 : lexLt y x) : False := by
  rcases h1 with ⟨n1, heq1, hx1, hy1⟩
  rcases h2 with ⟨n2, heq2, hy2, hx2⟩
  rcases lt_trichotomy n1 n2 with hlt | rfl | hgt
  · have := heq2 n1 hlt
    rw [hy1, hx1] at this
    exact Bool.noConfusion this
  · rw [hx1] at hx2
    exact Bool.noConfusion hx2
  · have := heq1 n2 hgt
    rw [hx2, hy2] at this
    exact Bool.noConfusion this

private lemma lexLt_trichotomous {x y : ℕ → Bool} (hne : x ≠ y) : lexLt x y ∨ lexLt y x := by
  have hex : ∃ n, x n ≠ y n := by
    by_contra h
    exact hne (funext fun n => Classical.byContradiction fun hn => h ⟨n, hn⟩)
  let n := Nat.find hex
  have hn : x n ≠ y n := Nat.find_spec hex
  have hmin : ∀ k < n, x k = y k := fun k hk => by
    by_contra h
    exact Nat.find_min hex hk h
  cases hx : x n <;> cases hy : y n
  · exact absurd (hx.trans hy.symm) hn
  · exact Or.inl ⟨n, hmin, hx, hy⟩
  · exact Or.inr ⟨n, fun k hk => (hmin k hk).symm, hy, hx⟩
  · exact absurd (hx.trans hy.symm) hn

private lemma countable_of_wf_lexLt (H : Set (ℕ → Bool))
    (hwf : WellFounded (fun a b : H => lexLt a.1 b.1)) : H.Countable := by
  let Hnm : Set (ℕ → Bool) := {x ∈ H | ∃ y ∈ H, lexLt x y}
  have hmax : (H \ Hnm).Subsingleton := by
    rintro x ⟨hxH, hxnm⟩ y ⟨hyH, hynm⟩
    by_contra hne
    rcases lexLt_trichotomous hne with hxy | hyx
    · exact hxnm ⟨hxH, y, hyH, hxy⟩
    · exact hynm ⟨hyH, x, hxH, hyx⟩
  have hnm_cnt : Hnm.Countable := by
    have hsucc : ∀ x : Hnm, ∃ y : H, lexLt x.1 y.1 ∧ ∀ z : H, lexLt x.1 z.1 → ¬ lexLt z.1 y.1 := by
      intro x
      have hne : Set.Nonempty {y : H | lexLt x.1 y.1} := by
        rcases x.2.2 with ⟨y, hyH, hxy⟩
        exact ⟨⟨y, hyH⟩, hxy⟩
      refine ⟨hwf.min {y : H | lexLt x.1 y.1} hne, hwf.min_mem _ hne, ?_⟩
      intro z hz hlt
      exact hwf.not_lt_min _ hz hlt
    choose s hs_lt hs_min using hsucc
    choose n hn_eq hxn hsn using hs_lt
    let f : Hnm → ℕ × List Bool := fun x => (n x, List.ofFn (fun i : Fin (n x) => x.1 i.1))
    have hf : Function.Injective f := by
      intro x y hxy
      have hn : n x = n y := congrArg Prod.fst hxy
      have hl : List.ofFn (fun i : Fin (n x) => x.1 i.1) =
          List.ofFn (fun i : Fin (n y) => y.1 i.1) := congrArg Prod.snd hxy
      have hagree : ∀ k < n x, x.1 k = y.1 k := by
        intro k hk
        have h1 : (List.ofFn (fun i : Fin (n x) => x.1 i.1))[k]'(by simp [hk]) = x.1 k := by
          simp
        have h2 : (List.ofFn (fun i : Fin (n y) => y.1 i.1))[k]'(by simp [← hn, hk]) = y.1 k := by
          simp
        rw [← h1, ← h2]
        congr 1
      by_contra hne
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      rcases lexLt_trichotomous hne' with hlt | hlt
      · have hy_lt_sx : lexLt y.1 (s x).1 :=
          ⟨n x, fun k hk => (hagree k hk).symm.trans (hn_eq x k hk), hn ▸ hxn y, hsn x⟩
        exact hs_min x ⟨y.1, y.2.1⟩ hlt hy_lt_sx
      · have hx_lt_sy : lexLt x.1 (s y).1 :=
          ⟨n y, fun k hk => (hagree k (hn.symm ▸ hk)).trans (hn_eq y k hk), hn.symm ▸ hxn x, hsn y⟩
        exact hs_min y ⟨x.1, x.2.1⟩ hlt hx_lt_sy
    exact Set.countable_coe_iff.mp (hf.countable)
  have hsub : H ⊆ Hnm ∪ (H \ Hnm) := fun x hx =>
    if h : x ∈ Hnm then Or.inl h else Or.inr ⟨hx, h⟩
  exact (hnm_cnt.union hmax.countable).mono hsub

private noncomputable def sierpColor (x y : ℕ → Bool) : Bool :=
  decide ((WellOrderingRel x y ∧ lexLt x y) ∨ (WellOrderingRel y x ∧ lexLt y x))

theorem OMA.solution : type_of% @OMA.S_mo_498813.main := by
  refine ⟨sierpColor, ?_, ?_⟩
  · intro x y
    unfold sierpColor
    exact decide_eq_decide.mpr or_comm
  · intro H b hmono
    cases b
    · -- b = false: on H, lexLt y x ↔ WellOrderingRel x y
      let flip : (ℕ → Bool) → (ℕ → Bool) := fun f n => !(f n)
      have hflip_inj : Function.Injective flip := by
        intro f g h
        funext n
        have := congrFun h n
        exact Bool.not_inj this
      have hflip_lex : ∀ x y, lexLt (flip x) (flip y) ↔ lexLt y x := by
        intro x y
        constructor
        · rintro ⟨n, heq, hx, hy⟩
          refine ⟨n, fun k hk => (Bool.not_inj (heq k hk)).symm, ?_, ?_⟩
          · simpa [flip] using hy
          · simpa [flip] using hx
        · rintro ⟨n, heq, hy, hx⟩
          refine ⟨n, fun k hk => congrArg (!·) (heq k hk).symm, ?_, ?_⟩
          · simp [flip, hx]
          · simp [flip, hy]
      have hwf_img : WellFounded (fun a b : flip '' H => lexLt a.1 b.1) := by
        refine Subrelation.wf ?_
          (InvImage.wf (fun a : flip '' H => Classical.choose a.2)
            (IsWellFounded.wf (r := WellOrderingRel)))
        intro a b hab
        let xa := Classical.choose a.2
        let xb := Classical.choose b.2
        have hxa : xa ∈ H ∧ flip xa = a.1 := Classical.choose_spec a.2
        have hxb : xb ∈ H ∧ flip xb = b.1 := Classical.choose_spec b.2
        have hlex_ba : lexLt xb xa := (hflip_lex xa xb).mp (by rw [hxa.2, hxb.2]; exact hab)
        have hne : xa ≠ xb := fun h => lexLt_irrefl xa (h ▸ hlex_ba)
        have hc := hmono xa hxa.1 xb hxb.1 hne
        unfold sierpColor at hc
        rw [decide_eq_false_iff_not] at hc
        have hnotW : ¬ WellOrderingRel xb xa := fun hW => hc (Or.inr ⟨hW, hlex_ba⟩)
        rcases trichotomous_of WellOrderingRel xa xb with hW | heq | hW
        · exact hW
        · exact absurd heq hne
        · exact absurd hW hnotW
      have : Countable (flip '' H) := Set.countable_coe_iff.mpr (countable_of_wf_lexLt (flip '' H) hwf_img)
      have hinj : Function.Injective (fun x : H => (⟨flip x.1, Set.mem_image_of_mem flip x.2⟩ : flip '' H)) :=
        fun a b h => Subtype.ext (hflip_inj (congrArg Subtype.val h))
      exact Set.countable_coe_iff.mp hinj.countable
    · -- b = true: on H, lexLt x y ↔ WellOrderingRel x y
      have hwf : WellFounded (fun a b : H => lexLt a.1 b.1) := by
        refine Subrelation.wf ?_
          (InvImage.wf Subtype.val (IsWellFounded.wf (r := WellOrderingRel)))
        intro a b hab
        have hne : a.1 ≠ b.1 := fun h => lexLt_irrefl a.1 (h ▸ hab)
        have hc := hmono a.1 a.2 b.1 b.2 hne
        unfold sierpColor at hc
        rw [decide_eq_true_iff] at hc
        rcases hc with ⟨hW, _⟩ | ⟨_, hba⟩
        · exact hW
        · exact absurd hba (fun h => lexLt_asymm hab h)
      exact countable_of_wf_lexLt H hwf

end
