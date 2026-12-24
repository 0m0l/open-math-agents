import OMAStatements.S_mo_232169
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Sum

open OMA.S_mo_232169

namespace OMA.P_mo_232169

theorem deg_le (r₁ r₂ n : ℕ) (m : SymMono (r₁ + r₂) n) : symFiltDeg r₁ r₂ n m ≤ n :=
  le_trans (Nat.le_add_right _ _) ((Fin.sum_univ_add _).symm.trans m.2).le

def sliceEquiv (r₁ r₂ n p : ℕ) (hp : p ≤ n) :
    SymSlice r₁ r₂ n p ≃ SymMono r₁ p × SymMono r₂ (n - p) :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun m : Fin (r₁ + r₂) → ℕ => ∑ i, m i = n)
    (fun m => ∑ i, m (Fin.castAdd r₂ i) = p)).trans <|
  ((Fin.appendEquiv r₁ r₂).symm.subtypeEquiv
    (q := fun y => ∑ i, y.1 i = p ∧ ∑ i, y.2 i = n - p)
    fun m => by simp [Fin.appendEquiv, Fin.sum_univ_add]; omega).trans
    (Equiv.subtypeProdEquivProd (p := fun a : Fin r₁ → ℕ => ∑ i, a i = p)
      (q := fun b : Fin r₂ → ℕ => ∑ i, b i = n - p))

def sigmaEquiv (r₁ r₂ n : ℕ) :
    SymMono (r₁ + r₂) n ≃ Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1) :=
  (Equiv.sigmaFiberEquiv fun m =>
      (⟨_, Nat.lt_succ_of_le (deg_le r₁ r₂ n m)⟩ : Fin (n + 1))).symm.trans
    (Equiv.sigmaCongrRight fun p =>
      (Equiv.subtypeEquivRight fun _ => Fin.ext_iff).trans
        (sliceEquiv r₁ r₂ n p.1 (Nat.lt_succ_iff.1 p.2)))

theorem sumAmple {Obj : Type} (O_X : Obj) (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
    (IsGlobGen : Obj → Prop) (E' E'' : Obj)
    (htens : ∀ A B, IsGlobGen A → IsGlobGen B → IsGlobGen (tens A B))
    (hsymm : ∀ A B C, IsGlobGen (tens (tens A B) C) ↔ IsGlobGen (tens (tens A C) B))
    (hO : ∀ A, IsGlobGen (tens O_X A) ↔ IsGlobGen A)
    (h1 : IsHartshorneAmple tens sym IsGlobGen E')
    (h2 : IsHartshorneAmple tens sym IsGlobGen E'') :
    ∀ F, ∃ N : ℕ, ∀ n, N ≤ n → ∀ p, p ≤ n →
      IsGlobGen (tens (tens F (sym p E')) (sym (n - p) E'')) := by
  intro F
  have ⟨a, ha⟩ := h1 F
  have ⟨b, hb⟩ := h2 O_X
  choose c hc using fun p => h2 (tens F (sym p E'))
  choose d hd using fun q => h1 (tens F (sym q E''))
  refine ⟨a + b + (Finset.range a).sup c + (Finset.range b).sup d, fun n hn p hp => ?_⟩
  by_cases hpa : p < a
  · have := Finset.le_sup (f := c) (Finset.mem_range.2 hpa)
    exact hc p _ (by omega)
  · by_cases hq : b ≤ n - p
    · exact htens _ _ (ha p (by omega)) ((hO _).1 (hb _ hq))
    · have := Finset.le_sup (f := d) (Finset.mem_range.2 (not_le.1 hq))
      exact (hsymm _ _ _).1 (hd _ p (by omega))

end OMA.P_mo_232169

open OMA.P_mo_232169 in
theorem OMA.solution : type_of% @OMA.S_mo_232169.main := by
  refine ⟨fun r₁ r₂ n => ⟨deg_le r₁ r₂ n,
    fun p hp => ⟨_, _, (sliceEquiv r₁ r₂ n p hp).left_inv, (sliceEquiv r₁ r₂ n p hp).right_inv⟩,
    _, _, (sigmaEquiv r₁ r₂ n).left_inv, (sigmaEquiv r₁ r₂ n).right_inv⟩, ?_, ?_⟩
  · intro Obj O_X tens sym IsGlobGen E' E'' Esum htens hsymm hO hsum h0'' h0'
    exact ⟨fun h => ⟨fun F => (h F).imp fun N hN n hn =>
        (h0'' F n).1 (Nat.sub_self n ▸ (hsum F n).1 (hN n hn) n le_rfl),
      fun F => (h F).imp fun N hN n hn => (h0' F n).1 ((hsum F n).1 (hN n hn) 0 n.zero_le)⟩,
      fun ⟨h1, h2⟩ F => (sumAmple O_X tens sym IsGlobGen E' E'' htens hsymm hO h1 h2 F).imp
        fun N hN n hn => (hsum F n).2 (hN n hn)⟩
  · intro Obj O_X zeroObj tens sym SES IsGlobGen Vanish hz hzv hles hgg htens hsymm hO hdir h33
    have filt : ∀ k Q B, HasFiltration SES zeroObj k Q B →
        (∀ j, IsGlobGen (Q j)) → (∀ j i, 1 ≤ i → Vanish i (Q j)) →
        IsGlobGen B ∧ ∀ i, 1 ≤ i → Vanish i B := by
      intro k
      induction k with
      | zero => exact fun Q B h _ _ => h ▸ ⟨hz, hzv⟩
      | succ k ih =>
        intro Q B ⟨A, hA, hs⟩ hQ hQv
        have ⟨hAg, hAv⟩ := ih _ A hA (fun _ => hQ _) (fun _ => hQv _)
        exact ⟨hgg _ _ _ hs hAg (hQ 0) (hAv 1 le_rfl),
          fun i hi => hles _ _ _ hs i hi (hAv i hi) (hQv 0 i hi)⟩
    have hE2 : ∀ E' E E'',
        IsHartshorneAmple tens sym IsGlobGen E' →
        IsHartshorneAmple tens sym IsGlobGen E'' →
        IsBundleExt tens sym SES zeroObj E' E E'' →
        IsHartshorneAmple tens sym IsGlobGen E ∧ IsCohAmple tens sym Vanish E := by
      intro E' E E'' h1 h2 hext
      have ⟨Esum, hsG, hsV⟩ := hdir E' E''
      have hamp : IsHartshorneAmple tens sym IsGlobGen Esum := fun F =>
        (sumAmple O_X tens sym IsGlobGen E' E'' htens hsymm hO h1 h2 F).imp
          fun N hN n hn => (hsG F n).2 (hN n hn)
      refine forall_and.1 fun F => ?_
      have ⟨N1, hN1⟩ := hamp F
      have ⟨N2, hN2⟩ := h33 Esum hamp F
      have H := fun n (hn : N1 + N2 ≤ n) => filt _ _ _ (hext F n)
        (fun j => (hsG F n).1 (hN1 n (by omega)) j.1 (Nat.lt_succ_iff.1 j.2))
        (fun j i hi => hsV F n i hi (hN2 n (by omega) i hi) j.1 (Nat.lt_succ_iff.1 j.2))
      exact ⟨⟨_, fun n hn => (H n hn).1⟩, _, fun n hn => (H n hn).2⟩
    refine ⟨hE2, fun m hm Q E hQ h => ?_⟩
    suffices IsHartshorneAmple tens sym IsGlobGen E from ⟨this, h33 E this⟩
    induction m generalizing E with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => exact h ▸ hQ 0
      | succ m =>
        have ⟨E', h1, h2⟩ := h
        exact (hE2 _ _ _ (ih (by omega) _ _ (fun _ => hQ _) h1) (hQ _) h2).1
