import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1
import Mathlib

/-! Split the five seven-block seeds of this step: three alone, the last two together. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R1
open Finset

private abbrev Block := Finset Nat
private abbrev Catalog := Finset Block
private def stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
private def rows : Finset (Finset (Fin 16)) := (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ stars, (r ∩ s).card ≤ 1
private def V : Finset (Finset (Fin 16)) := stars ∪ rows
private def mask (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, 2 ^ i.val
private def codes (k : Finset ↥V) := k.image (fun v => mask v.val)
private def ValidPairs (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) :=
  ∀ x y : ↥V, x ≠ y →
    (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
    (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)
private def Cover (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) : Prop :=
  P.card = 95 ∧ (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
  (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧ ValidPairs P K
private def Realized (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) (b : Finset Nat) : Prop :=
  ∃ p ∈ P, codes (K p) = b
private def Excluded (k : Catalog) := ¬ ∃ P K, Cover P K ∧ ∀ t ∈ k, Realized P K t
private def ClosedSeed (seed finalBlocks : Catalog) : Prop :=
  ∀ t ∈ finalBlocks, Excluded (insert t seed)

/-- Seed and final blocks of seed a. -/
private def seeda : Catalog := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,260,1025,2560,8194,53256},{240,513,2056,4098,16640,41988}}
private def seedaFinal : Catalog := {{20,264,5120,10305,17026,32800},{24,260,5120,10305,17026,32800},{24,1056,4100,10305,17026,33024},{36,264,5120,10305,17026,32784},{36,1032,4112,10305,17026,33024},{40,260,5120,10305,17026,32784},{260,1032,4112,10305,17026,32800},{264,1056,4100,10305,17026,32784}}

/-- Seed and final blocks of seed b. -/
private def seedb : Catalog := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,257,516,3072,8194,53256},{240,513,2056,4098,16640,41988}}
private def seedbFinal : Catalog := {{20,264,5120,10305,17026,32800},{24,260,5120,10305,17026,32800},{24,1056,4100,10305,17026,33024},{36,264,5120,10305,17026,32784},{36,1032,4112,10305,17026,33024},{40,260,5120,10305,17026,32784},{260,1032,4112,10305,17026,32800},{264,1056,4100,10305,17026,32784}}

/-- Seed and final blocks of seed c. -/
private def seedc : Catalog := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2560,4098,16385,41988},{240,513,1026,2052,8448,53256}}
private def seedcFinal : Catalog := {{20,264,5120,10305,17026,32800},{24,260,5120,10305,17026,32800},{24,1056,4100,10305,17026,33024},{36,264,5120,10305,17026,32784},{36,1032,4112,10305,17026,33024},{40,260,5120,10305,17026,32784},{260,1032,4112,10305,17026,32800},{264,1056,4100,10305,17026,32784}}

/-- Seed and final blocks of seed d. -/
private def seedd : Catalog := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,513,2056,4098,16640,41988},{240,516,1025,2050,8448,53256}}
private def seeddFinal : Catalog := {{20,264,5120,10305,17026,32800},{24,260,5120,10305,17026,32800},{24,1056,4100,10305,17026,33024},{36,264,5120,10305,17026,32784},{36,1032,4112,10305,17026,33024},{40,260,5120,10305,17026,32784},{260,1032,4112,10305,17026,32800},{264,1056,4100,10305,17026,32784}}

/-- Seed and final blocks of seed e. -/
private def seede : Catalog := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,513,1026,2052,8448,53256},{240,520,2050,4097,16640,41988}}
private def seedeFinal : Catalog := {{20,264,5120,10305,17026,32800},{24,260,5120,10305,17026,32800},{24,1056,4100,10305,17026,33024},{36,264,5120,10305,17026,32784},{36,1032,4112,10305,17026,33024},{40,260,5120,10305,17026,32784},{260,1032,4112,10305,17026,32800},{264,1056,4100,10305,17026,32784}}

def H1 : Prop := ClosedSeed seeda seedaFinal
def H2 : Prop := ClosedSeed seedb seedbFinal
def H3 : Prop := ClosedSeed seedc seedcFinal
def H4 : Prop :=
  ClosedSeed seedd seeddFinal ∧
  ClosedSeed seede seedeFinal

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  show _ ∧ _ ∧ _ ∧ _ ∧ _
  exact ⟨h1, h2, h3, (show _ ∧ _ from h4).1, (show _ ∧ _ from h4).2⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R1
