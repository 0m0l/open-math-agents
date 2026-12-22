import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1
import Mathlib

/- Split the closed seed of H4.R1.H3 into its eight final anchor blocks, grouped in pairs.
   Hole Hk excludes the single-catalog extension for each of two final blocks `last`
   (parent catalogs 72+2(k-1) and 73+2(k-1)); for a fixed `last` the statement is verbatim the
   per-representative certificate statement. -/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ last ∈ ({{20,264,5120,10305,17026,32800}, {36,264,5120,10305,17026,32784}} : Finset (Finset Nat)),
  let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let rows := (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ stars, (r ∩ s).card ≤ 1
  let V := stars ∪ rows
  let seed : Finset (Finset Nat) := {{34,132,1808,10305,53256},
    {17,72,6432,17026,41988},
    {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816},
    {15,1088,6432,8320,16400,33280},
    {240,264,2050,4608,16385,41988},
    {240,260,1025,2560,8194,53256},
    last}
  ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
    (P.card = 95 ∧
    (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
    (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
    ∀ x y : ↥V, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
      (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) ∧
    (∀ b ∈ seed, ∃ p ∈ P, (K p).image (fun v : ↥V => ∑ i ∈ v.val, (2 : Nat)^i.val) = b)

def H2 : Prop :=
  ∀ last ∈ ({{36,1032,4112,10305,17026,33024}, {24,260,5120,10305,17026,32800}} : Finset (Finset Nat)),
  let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let rows := (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ stars, (r ∩ s).card ≤ 1
  let V := stars ∪ rows
  let seed : Finset (Finset Nat) := {{34,132,1808,10305,53256},
    {17,72,6432,17026,41988},
    {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816},
    {15,1088,6432,8320,16400,33280},
    {240,264,2050,4608,16385,41988},
    {240,260,1025,2560,8194,53256},
    last}
  ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
    (P.card = 95 ∧
    (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
    (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
    ∀ x y : ↥V, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
      (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) ∧
    (∀ b ∈ seed, ∃ p ∈ P, (K p).image (fun v : ↥V => ∑ i ∈ v.val, (2 : Nat)^i.val) = b)

def H3 : Prop :=
  ∀ last ∈ ({{40,260,5120,10305,17026,32784}, {260,1032,4112,10305,17026,32800}} : Finset (Finset Nat)),
  let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let rows := (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ stars, (r ∩ s).card ≤ 1
  let V := stars ∪ rows
  let seed : Finset (Finset Nat) := {{34,132,1808,10305,53256},
    {17,72,6432,17026,41988},
    {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816},
    {15,1088,6432,8320,16400,33280},
    {240,264,2050,4608,16385,41988},
    {240,260,1025,2560,8194,53256},
    last}
  ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
    (P.card = 95 ∧
    (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
    (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
    ∀ x y : ↥V, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
      (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) ∧
    (∀ b ∈ seed, ∃ p ∈ P, (K p).image (fun v : ↥V => ∑ i ∈ v.val, (2 : Nat)^i.val) = b)

def H4 : Prop :=
  ∀ last ∈ ({{24,1056,4100,10305,17026,33024}, {264,1056,4100,10305,17026,32784}} : Finset (Finset Nat)),
  let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let rows := (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ stars, (r ∩ s).card ≤ 1
  let V := stars ∪ rows
  let seed : Finset (Finset Nat) := {{34,132,1808,10305,53256},
    {17,72,6432,17026,41988},
    {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816},
    {15,1088,6432,8320,16400,33280},
    {240,264,2050,4608,16385,41988},
    {240,260,1025,2560,8194,53256},
    last}
  ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
    (P.card = 95 ∧
    (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
    (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
    ∀ x y : ↥V, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
      (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) ∧
    (∀ b ∈ seed, ∃ p ∈ P, (K p).image (fun v : ↥V => ∑ i ∈ v.val, (2 : Nat)^i.val) = b)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  have c1 := h1 {20,264,5120,10305,17026,32800} (Finset.mem_insert_self _ _)
  have c2 := h1 {36,264,5120,10305,17026,32784} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have c3 := h2 {36,1032,4112,10305,17026,33024} (Finset.mem_insert_self _ _)
  have c4 := h2 {24,260,5120,10305,17026,32800} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have c5 := h3 {40,260,5120,10305,17026,32784} (Finset.mem_insert_self _ _)
  have c6 := h3 {260,1032,4112,10305,17026,32800} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have c7 := h4 {24,1056,4100,10305,17026,33024} (Finset.mem_insert_self _ _)
  have c8 := h4 {264,1056,4100,10305,17026,32784} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  clear h1 h2 h3 h4
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rintro ⟨P, K, cover, real⟩
    refine c1 ⟨P, K, cover, ?_⟩
    intro b hb
    apply real
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rintro ⟨P, K, cover, real⟩
    refine c2 ⟨P, K, cover, ?_⟩
    intro b hb
    apply real
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rintro ⟨P, K, cover, real⟩
    refine c3 ⟨P, K, cover, ?_⟩
    intro b hb
    apply real
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rintro ⟨P, K, cover, real⟩
    refine c4 ⟨P, K, cover, ?_⟩
    intro b hb
    apply real
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rintro ⟨P, K, cover, real⟩
    refine c5 ⟨P, K, cover, ?_⟩
    intro b hb
    apply real
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rintro ⟨P, K, cover, real⟩
    refine c6 ⟨P, K, cover, ?_⟩
    intro b hb
    apply real
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rintro ⟨P, K, cover, real⟩
    refine c7 ⟨P, K, cover, ?_⟩
    intro b hb
    apply real
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rintro ⟨P, K, cover, real⟩
    refine c8 ⟨P, K, cover, ?_⟩
    intro b hb
    apply real
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R1
