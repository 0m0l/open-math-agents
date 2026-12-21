import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Cover one interval of the profile-267 tree at internal height 88. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators
open private SharpCheck.Inv FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private Profile267Arm991.Covers Profile267Arm991.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1

private def boundary : List (Nat × Nat × List Nat × Nat × Nat) := Id.run do
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1569610125567928155384797661757440,980105520077795638412707995219805,[8191, 6121, 991, 127, 73, 43, 23],8191,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1519026986755680470689779768360960,948516232164166283200773565878085,[7927, 6121, 127, 73, 43, 23],7927,4)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1177207594175946116538598246318080,735049225959943670708004543356765,[6143, 6121, 991, 127, 73, 43, 23],6143,5)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1202882369179132441345917934632960,751083182703982813126183382492335,[6277, 6121, 991, 127, 23],6277,4),
    (1692235916627922542524234979082240,1056685611989624378320427823927005,[8831, 6121, 991, 127, 73, 43],8831,5),
    (1790336549475918052235784832942080,1117949685519087370246603686892765,[9343, 6121, 991, 127, 43, 23],9343,4),
    (2345601459619455136501549435453440,1464713914207336883141247536257555,[12241, 991, 127, 73, 43, 23],12241,4),
    (2273942012968770916516940753141760,1419962422996361963257673761356785,[11867, 6121, 991, 127, 73],11867,5),
    (3031922683958361222022587670855680,1893323116126353361812266952553165,[15823, 6121, 991, 127, 73],15823,4)]
  return (f1 ++ f2) ++ (f3 ++ f4)

private def checked : Prop := FastSharp.runOf 12 8 88 Profile267Arm991.table boundary
  191602798531241229905370808320 119656393612232406105812232355 [6121, 991, 127, 73, 43, 23] 6121 4 ≠ 0

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1569610125567928155384797661757440,980105520077795638412707995219805,[8191, 6121, 991, 127, 73, 43, 23],8191,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1519026986755680470689779768360960,948516232164166283200773565878085,[7927, 6121, 127, 73, 43, 23],7927,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1177207594175946116538598246318080,735049225959943670708004543356765,[6143, 6121, 991, 127, 73, 43, 23],6143,5)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1202882369179132441345917934632960,751083182703982813126183382492335,[6277, 6121, 991, 127, 23],6277,4),
    (1692235916627922542524234979082240,1056685611989624378320427823927005,[8831, 6121, 991, 127, 73, 43],8831,5),
    (1790336549475918052235784832942080,1117949685519087370246603686892765,[9343, 6121, 991, 127, 43, 23],9343,4),
    (2345601459619455136501549435453440,1464713914207336883141247536257555,[12241, 991, 127, 73, 43, 23],12241,4),
    (2273942012968770916516940753141760,1419962422996361963257673761356785,[11867, 6121, 991, 127, 73],11867,5),
    (3031922683958361222022587670855680,1893323116126353361812266952553165,[15823, 6121, 991, 127, 73],15823,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

theorem combine (certificate : checked) : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro g1 g2 g3 g4 p prime high mod3 far T allowed balance st member inv
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1569610125567928155384797661757440,980105520077795638412707995219805,[8191, 6121, 991, 127, 73, 43, 23],8191,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1519026986755680470689779768360960,948516232164166283200773565878085,[7927, 6121, 127, 73, 43, 23],7927,4)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1177207594175946116538598246318080,735049225959943670708004543356765,[6143, 6121, 991, 127, 73, 43, 23],6143,5)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1202882369179132441345917934632960,751083182703982813126183382492335,[6277, 6121, 991, 127, 23],6277,4),
    (1692235916627922542524234979082240,1056685611989624378320427823927005,[8831, 6121, 991, 127, 73, 43],8831,5),
    (1790336549475918052235784832942080,1117949685519087370246603686892765,[9343, 6121, 991, 127, 43, 23],9343,4),
    (2345601459619455136501549435453440,1464713914207336883141247536257555,[12241, 991, 127, 73, 43, 23],12241,4),
    (2273942012968770916516940753141760,1419962422996361963257673761356785,[11867, 6121, 991, 127, 73],11867,5),
    (3031922683958361222022587670855680,1893323116126353361812266952553165,[15823, 6121, 991, 127, 73],15823,4)]
  let frontier : List (Nat × Nat × List Nat × Nat × Nat) := (f1 ++ f2) ++ (f3 ++ f4)
  have covers : ∀ st ∈ frontier, Profile267Arm991.Covers st := by
    intro s listed p prime high mod3 far T allowed balance seen
    simp only [frontier,List.mem_append] at listed
    rcases listed with (i1 | i2) | (i3 | i4)
    · exact g1 p prime high mod3 far T allowed balance s i1 seen
    · exact g2 p prime high mod3 far T allowed balance s i2 seen
    · exact g3 p prime high mod3 far T allowed balance s i3 seen
    · exact g4 p prime high mod3 far T allowed balance s i4 seen
  have boundaryCover : ∀ s ∈ boundary, Profile267Arm991.Covers s := by
    intro s listed
    change s ∈ frontier at listed
    exact covers s listed
  have root : Profile267Arm991.Covers (191602798531241229905370808320,119656393612232406105812232355,[6121, 991, 127, 73, 43, 23],6121,4) :=
    Profile267Arm991.of_check (st := (191602798531241229905370808320,119656393612232406105812232355,[6121, 991, 127, 73, 43, 23],6121,4)) (frontier := boundary) boundaryCover certificate
  obtain rfl := List.mem_singleton.mp member
  exact root p prime high mod3 far T allowed balance inv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.H1 := combine (by
  unfold checked boundary
  decide +kernel)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
