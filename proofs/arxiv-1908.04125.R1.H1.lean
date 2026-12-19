import OMAReductions.R_arxiv_1908_04125_R1
import Mathlib

-- Step arxiv-1908.04125.R1.H1: the exact factorization lemma for minimal logarithmic signatures.
-- Credit: @pankajarm
-- The parent reduction supplies the block-embedding, splitting, and length lemmas below.
-- An exact factorization gives each group element a unique pair of subgroup elements.

open OMA.R_arxiv_1908_04125_R1

theorem OMA.solution : OMA.R_arxiv_1908_04125_R1.H1 := by
  intro G _ _ A B hab hcard ⟨α, hα, hαlen⟩ ⟨β, hβ, hβlen⟩
  let ea : A ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let eb : B ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  have hbij : Function.Bijective (fun x : A × B => (x.1 : G) * (x.2 : G)) :=
    Subgroup.isComplement'_of_card_mul_and_disjoint hcard (disjoint_iff.mpr hab)
  have hpa (l : List A) : (l.map ea).prod = (l.prod : G) := prod_map_subtype A l
  have hpb (l : List B) : (l.map eb).prod = (l.prod : G) := prod_map_subtype B l
  refine ⟨α.map (fun s => s.map ea) ++ β.map (fun s => s.map eb), ?_, ?_⟩
  · intro g
    obtain ⟨⟨a, b⟩, hg⟩ := hbij.2 g
    obtain ⟨u, ⟨hu, hpu⟩, huniqU⟩ := hα a
    obtain ⟨v, ⟨hv, hpv⟩, huniqV⟩ := hβ b
    refine ⟨u.map ea ++ v.map eb, ⟨?_, ?_⟩, ?_⟩
    · exact List.rel_append (forall₂_map_embedding ea α u hu) (forall₂_map_embedding eb β v hv)
    · simpa only [List.prod_append, hpa, hpb, hpu, hpv] using hg
    · rintro l ⟨hl, hpl⟩
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := forall₂_append_split _ _ _ l hl
      obtain ⟨u', hu', rfl⟩ := forall₂_of_map_embedding ea α l₁ h₁
      obtain ⟨v', hv', rfl⟩ := forall₂_of_map_embedding eb β l₂ h₂
      have hpair : (u'.prod, v'.prod) = (a, b) := by
        apply hbij.1
        exact (by simpa only [List.prod_append, hpa, hpb] using hpl : (u'.prod : G) * (v'.prod : G) = g).trans hg.symm
      rw [huniqU u' ⟨hu', congrArg Prod.fst hpair⟩, huniqV v' ⟨hv', congrArg Prod.snd hpair⟩]
  · simpa [List.map_append, List.map_map, Function.comp_def, ← hcard,
      weight_mul Nat.card_pos.ne' Nat.card_pos.ne', hαlen, hβlen]
