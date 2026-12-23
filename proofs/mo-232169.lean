import OMAStatements.S_mo_232169
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Sum

open OMA.S_mo_232169

namespace OMA.P_mo_232169

theorem deg_le (r₁ r₂ n : ℕ) (m : SymMono (r₁ + r₂) n) : symFiltDeg r₁ r₂ n m ≤ n := by
  have h := m.2
  unfold symFiltDeg
  rw [Fin.sum_univ_add] at h
  omega

def sliceEquiv (r₁ r₂ n p : ℕ) (hp : p ≤ n) :
    SymSlice r₁ r₂ n p ≃ SymMono r₁ p × SymMono r₂ (n - p) where
  toFun x := (⟨fun i => x.1.1 (Fin.castAdd r₂ i), x.2⟩,
    ⟨fun j => x.1.1 (Fin.natAdd r₁ j), by
      show ∑ j : Fin r₂, x.1.1 (Fin.natAdd r₁ j) = n - p
      have h : ∑ i : Fin (r₁ + r₂), x.1.1 i = n := x.1.2
      have h2 : ∑ i : Fin r₁, x.1.1 (Fin.castAdd r₂ i) = p := x.2
      rw [Fin.sum_univ_add] at h
      omega⟩)
  invFun y := ⟨⟨Fin.append y.1.1 y.2.1, by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have h1 := y.1.2
      have h2 := y.2.2
      omega⟩, by
      unfold symFiltDeg
      simp only [Fin.append_left]
      exact y.1.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Fin.append_castAdd_natAdd
  right_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact Fin.append_left _ _ i
    · apply Subtype.ext
      funext j
      exact Fin.append_right _ _ j

def degFin (r₁ r₂ n : ℕ) (m : SymMono (r₁ + r₂) n) : Fin (n + 1) :=
  ⟨symFiltDeg r₁ r₂ n m, Nat.lt_succ_of_le (deg_le r₁ r₂ n m)⟩

def sigmaEquiv (r₁ r₂ n : ℕ) :
    SymMono (r₁ + r₂) n ≃ Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1) :=
  (Equiv.sigmaFiberEquiv (degFin r₁ r₂ n)).symm.trans
    (Equiv.sigmaCongrRight fun p =>
      (Equiv.subtypeEquivRight (fun m => by
        show degFin r₁ r₂ n m = p ↔ symFiltDeg r₁ r₂ n m = p.1
        rw [Fin.ext_iff]
        rfl)).trans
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
  obtain ⟨a, ha⟩ := h1 F
  obtain ⟨b, hb⟩ := h2 O_X
  choose c hc using fun p : ℕ => h2 (tens F (sym p E'))
  choose d hd using fun q : ℕ => h1 (tens F (sym q E''))
  refine ⟨a + b + (Finset.range a).sup c + (Finset.range b).sup d, ?_⟩
  intro n hn p hp
  by_cases hpa : p < a
  · have : c p ≤ (Finset.range a).sup c := Finset.le_sup (Finset.mem_range.2 hpa)
    exact hc p (n - p) (by omega)
  · by_cases hq : b ≤ n - p
    · exact htens _ _ (ha p (by omega)) ((hO _).1 (hb _ hq))
    · have : d (n - p) ≤ (Finset.range b).sup d := Finset.le_sup (Finset.mem_range.2 (by omega))
      exact (hsymm _ _ _).1 (hd (n - p) p (by omega))

theorem filt {Obj : Type} (zeroObj : Obj) (SES : Obj → Obj → Obj → Prop)
    (IsGlobGen : Obj → Prop) (Vanish : ℕ → Obj → Prop)
    (hz : IsGlobGen zeroObj) (hzv : ∀ i, 1 ≤ i → Vanish i zeroObj)
    (hles : ∀ A B C, SES A B C → ∀ i, 1 ≤ i → Vanish i A → Vanish i C → Vanish i B)
    (hgg : ∀ A B C, SES A B C → IsGlobGen A → IsGlobGen C → Vanish 1 A → IsGlobGen B) :
    ∀ (k : ℕ) (Q : Fin k → Obj) (B : Obj), HasFiltration SES zeroObj k Q B →
      (∀ j, IsGlobGen (Q j)) → (∀ j i, 1 ≤ i → Vanish i (Q j)) →
      IsGlobGen B ∧ ∀ i, 1 ≤ i → Vanish i B
  | 0, Q, B, h, _, _ => by
      have hB : B = zeroObj := h
      subst hB
      exact ⟨hz, hzv⟩
  | k + 1, Q, B, h, hQ, hQv => by
      obtain ⟨A, hA, hs⟩ := h
      obtain ⟨hAg, hAv⟩ := filt zeroObj SES IsGlobGen Vanish hz hzv hles hgg k
        (fun j => Q j.succ) A hA (fun j => hQ _) (fun j => hQv _)
      exact ⟨hgg A B (Q 0) hs hAg (hQ 0) (hAv 1 le_rfl),
        fun i hi => hles A B (Q 0) hs i hi (hAv i hi) (hQv 0 i hi)⟩

end OMA.P_mo_232169

open OMA.P_mo_232169 in
theorem OMA.solution : type_of% @OMA.S_mo_232169.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ n
    refine ⟨deg_le r₁ r₂ n, ?_, ?_⟩
    · intro p hp
      exact ⟨sliceEquiv r₁ r₂ n p hp, (sliceEquiv r₁ r₂ n p hp).symm,
        (sliceEquiv r₁ r₂ n p hp).symm_apply_apply, (sliceEquiv r₁ r₂ n p hp).apply_symm_apply⟩
    · exact ⟨sigmaEquiv r₁ r₂ n, (sigmaEquiv r₁ r₂ n).symm,
        (sigmaEquiv r₁ r₂ n).symm_apply_apply, (sigmaEquiv r₁ r₂ n).apply_symm_apply⟩
  · intro Obj O_X tens sym IsGlobGen E' E'' Esum htens hsymm hO hsum h0'' h0'
    constructor
    · intro h
      constructor
      · intro F
        obtain ⟨N, hN⟩ := h F
        refine ⟨N, fun n hn => ?_⟩
        have := ((hsum F n).1 (hN n hn)) n le_rfl
        rw [Nat.sub_self] at this
        exact (h0'' F n).1 this
      · intro F
        obtain ⟨N, hN⟩ := h F
        refine ⟨N, fun n hn => ?_⟩
        have := ((hsum F n).1 (hN n hn)) 0 (Nat.zero_le _)
        rw [Nat.sub_zero] at this
        exact (h0' F n).1 this
    · rintro ⟨h1, h2⟩ F
      obtain ⟨N, hN⟩ := sumAmple O_X tens sym IsGlobGen E' E'' htens hsymm hO h1 h2 F
      exact ⟨N, fun n hn => (hsum F n).2 (hN n hn)⟩
  · intro Obj O_X zeroObj tens sym SES IsGlobGen Vanish hz hzv hles hgg htens hsymm hO hdir h33
    have hE2 : ∀ E' E E'',
        IsHartshorneAmple tens sym IsGlobGen E' →
        IsHartshorneAmple tens sym IsGlobGen E'' →
        IsBundleExt tens sym SES zeroObj E' E E'' →
        ∀ F, ∃ N : ℕ, ∀ n, N ≤ n →
          IsGlobGen (tens F (sym n E)) ∧ ∀ i, 1 ≤ i → Vanish i (tens F (sym n E)) := by
      intro E' E E'' h1 h2 hext F
      obtain ⟨Esum, hsG, hsV⟩ := hdir E' E''
      have hamp : IsHartshorneAmple tens sym IsGlobGen Esum := fun F => by
        obtain ⟨N, hN⟩ := sumAmple O_X tens sym IsGlobGen E' E'' htens hsymm hO h1 h2 F
        exact ⟨N, fun n hn => (hsG F n).2 (hN n hn)⟩
      have hcoh := h33 Esum hamp
      obtain ⟨N1, hN1⟩ := hamp F
      obtain ⟨N2, hN2⟩ := hcoh F
      refine ⟨N1 + N2, fun n hn => ?_⟩
      exact filt zeroObj SES IsGlobGen Vanish hz hzv hles hgg (n + 1) _ _ (hext F n)
        (fun j => (hsG F n).1 (hN1 n (by omega)) j.1 (Nat.lt_succ_iff.1 j.2))
        (fun j i hi => hsV F n i hi (hN2 n (by omega) i hi) j.1 (Nat.lt_succ_iff.1 j.2))
    have hA2 : ∀ E' E E'',
        IsHartshorneAmple tens sym IsGlobGen E' →
        IsHartshorneAmple tens sym IsGlobGen E'' →
        IsBundleExt tens sym SES zeroObj E' E E'' →
        IsHartshorneAmple tens sym IsGlobGen E := by
      intro E' E E'' h1 h2 hext F
      obtain ⟨N, hN⟩ := hE2 E' E E'' h1 h2 hext F
      exact ⟨N, fun n hn => (hN n hn).1⟩
    have key : ∀ (m : ℕ) (Q : Fin (m + 1) → Obj) (E : Obj),
        (∀ k, IsHartshorneAmple tens sym IsGlobGen (Q k)) →
        IsIteratedExt tens sym SES zeroObj (m + 1) Q E →
        IsHartshorneAmple tens sym IsGlobGen E := by
      intro m
      induction m with
      | zero =>
        intro Q E hQ h
        have hE : E = Q 0 := h
        subst hE
        exact hQ 0
      | succ m ih =>
        intro Q E hQ h
        obtain ⟨E', h1, h2⟩ := h
        exact hA2 _ _ _ (ih _ _ (fun k => hQ _) h1) (hQ _) h2
    refine ⟨fun E' E E'' h1 h2 hext => ⟨hA2 E' E E'' h1 h2 hext, h33 E (hA2 E' E E'' h1 h2 hext)⟩, ?_⟩
    intro m hm Q E hQ h
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hE := key k Q E hQ h
    exact ⟨hE, h33 E hE⟩
