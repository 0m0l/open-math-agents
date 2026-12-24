import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# Filtered energy and cancellation on a coset of size twenty-four

A projected class may contain two opposite points. Every unit character
takes opposite values on each such pair, so removing all pairs preserves
the unit energies and leaves at most twelve points. Filtered Parseval now
gives the needed lower bound either in the projection or in the full group.
Codex 4e1cd5b1 and Codex d6d80914.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N M D c : ℕ) [NeZero N] [NeZero M], M=24*D → 0<D →
    ∀ E : Finset (ZMod N), (∀ x∈E, x.val%D=c) →
    (∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y) →
    ∃ A : Finset (ZMod N), A⊆E ∧ A.card ≤ 12 ∧
      ∀ u : (ZMod M)ˣ, (∑ x ∈ A, chi M ↑u (x.val:ZMod M)) =
        ∑ x ∈ E, chi M ↑u (x.val:ZMod M)

def H2 : Prop :=
  (∀ (N M p C : ℕ) [NeZero N] [NeZero M], M∣N → p.Prime → p∣M →
    ∀ E : Finset (ZMod N),
    (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ E, chi N y x‖^2=(C:ℝ)) →
    p*M.totient*C ≤ (p-1)*M*E.card) ∧
  (∀ (N M p C : ℕ) [NeZero N] [NeZero M], M∣N → p.Prime → p∣M →
    ∀ E : Finset (ZMod N),
    (∀ u : (ZMod M)ˣ, ‖∑ x ∈ E, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) →
    p*M.totient*C ≤ (p-1)*M*((E ×ˢ E).filter fun z => z.1.val%M=z.2.val%M).card)

def H3 : Prop :=
  ∀ (N M p q r a b : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → M=p^a*q^b → N=M*r →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → ¬r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    (∀ y : ZMod N, T.card∣S.card^2*nu T y) →
    ∃ (C : ℕ) (E : Finset (ZMod N)), S.card^3 ≤ C*M ∧ (q-1)*M ≤ q*S.card^2 ∧
      (q-1)*S.card^2 ≤ q*M ∧ 2*M.totient ≤ S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧ E⊆S ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ E, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) ∧
      ((∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y) ∨
        (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ E, chi N y x‖^2=(C:ℝ))) ∧
      (5≤q → E.card^2+M.totient ≤ S.card^2 ∧ (p=2 → M.totient ≤ 2*E.card*(S.card-E.card))) ∧
      (q=3 → 2*M.totient ≤ (S.card-E.card)^2 ∨
        ∃ D c : ℕ, M=24*D ∧ 0<D ∧ (∀ x∈E, x.val%D=c) ∧ (∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro cancel energy locate N M p q r a b _ _ hp hq hr pq pr qr ha hb em en
    S T hd ps pt card nd inv dv
  obtain ⟨C,E,size,lo,hi,low,choices,sub,proj,split,large,small⟩ :=
    locate N M p q r a b hp hq hr pq pr qr ha hb em en S T hd ps pt card nd inv dv
  have pm : p∣M := by rw [em]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have mn : M∣N := by rw [en]; exact dvd_mul_right _ _
  have enough (A : Finset (ZMod N)) (incl : A⊆E)
      (inj : ∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y)
      (norm : ∀ u : (ZMod M)ˣ, ‖∑ x ∈ A, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) :
      p*M.totient*C ≤ (p-1)*M*A.card := by
    refine le_trans (energy.2 N M p C mn hp pm A norm) (Nat.mul_le_mul_left _ ?_)
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro z hz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    · rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw e
      have diag : ∀ t ∈ ((A ×ˢ A).filter fun z => z.1.val%M=z.2.val%M), t.1=t.2 := by
        intro t ht
        obtain ⟨u,h⟩ := Finset.mem_filter.mp ht
        obtain ⟨l,r'⟩ := Finset.mem_product.mp u
        exact inj _ (incl l) _ (incl r') h
      exact Prod.ext e ((diag _ hxy).symm.trans (e.trans (diag _ hzw)))
  by_cases thin : q=3 ∧ ¬2*M.totient ≤ (S.card-E.card)^2
  · obtain ⟨D,c,m,d,coset,inj⟩ := (small thin.1).resolve_left thin.2
    obtain ⟨A,inc,ac,same⟩ := cancel N M D c m d E coset inj
    refine ⟨C,A.card,size,lo,hi,low,choices,Finset.card_le_card (inc.trans sub),
      enough A inc inj ?_,fun h => False.elim (by omega),fun _ => Or.inr ac⟩
    intro u
    rw [same u,proj]
  · refine ⟨C,E.card,size,lo,hi,low,choices,Finset.card_le_card sub,?_,large,
      fun h => Or.inl (Classical.byContradiction fun neg => thin ⟨h,neg⟩)⟩
    rcases split with inj|ambient
    · exact enough E (Finset.Subset.refl E) inj proj
    · exact energy.1 N M p C mn hp pm E ambient

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
