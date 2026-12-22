import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Cover one interval of the profile-267 tree at internal height 88. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators
open private SharpCheck.Inv FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private Profile267Arm991.Covers Profile267Arm991.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1

private def boundary : List (Nat × Nat × List Nat × Nat × Nat) := Id.run do
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1054581803115951729399160928993280,658469134048114930800284714649565,[6121, 5503, 991, 127, 73, 23],6121,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1058371544976218135483248080322560,660835793245804610342452050660395,[6143, 5503, 3061, 991, 127, 73, 23],6143,5)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1365685157645093974301951624478720,852750339094822260489112388993155,[7927, 5503, 3061, 127, 73, 23],7927,4)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1411162059968290847310997440430080,881150249467098414995120421123115,[8191, 5503, 3061, 991, 127, 73, 23],8191,4),
    (1521409095903313569757169115463680,949998517036252728949079286892715,[8831, 5503, 3061, 991, 127, 73],8831,5),
    (1609606724651331747714106455490560,1005077131091576180112246379508395,[9343, 5503, 3061, 991, 127, 23],9343,4)]
  return (f1 ++ f2) ++ (f3 ++ f4)

private def checked : Prop := FastSharp.runOf 12 8 88 Profile267Arm991.table boundary
  172260993648473003822143242240 107575418076803615553060727765 [5503, 3061, 991, 127, 73, 23] 5503 4 ≠ 0

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1054581803115951729399160928993280,658469134048114930800284714649565,[6121, 5503, 991, 127, 73, 23],6121,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1058371544976218135483248080322560,660835793245804610342452050660395,[6143, 5503, 3061, 991, 127, 73, 23],6143,5)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1365685157645093974301951624478720,852750339094822260489112388993155,[7927, 5503, 3061, 127, 73, 23],7927,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1411162059968290847310997440430080,881150249467098414995120421123115,[8191, 5503, 3061, 991, 127, 73, 23],8191,4),
    (1521409095903313569757169115463680,949998517036252728949079286892715,[8831, 5503, 3061, 991, 127, 73],8831,5),
    (1609606724651331747714106455490560,1005077131091576180112246379508395,[9343, 5503, 3061, 991, 127, 23],9343,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

theorem combine (certificate : checked) : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro g1 g2 g3 g4 p prime high mod3 far T allowed balance st member inv
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1054581803115951729399160928993280,658469134048114930800284714649565,[6121, 5503, 991, 127, 73, 23],6121,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1058371544976218135483248080322560,660835793245804610342452050660395,[6143, 5503, 3061, 991, 127, 73, 23],6143,5)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1365685157645093974301951624478720,852750339094822260489112388993155,[7927, 5503, 3061, 127, 73, 23],7927,4)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1411162059968290847310997440430080,881150249467098414995120421123115,[8191, 5503, 3061, 991, 127, 73, 23],8191,4),
    (1521409095903313569757169115463680,949998517036252728949079286892715,[8831, 5503, 3061, 991, 127, 73],8831,5),
    (1609606724651331747714106455490560,1005077131091576180112246379508395,[9343, 5503, 3061, 991, 127, 23],9343,4)]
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
  have root : Profile267Arm991.Covers (172260993648473003822143242240,107575418076803615553060727765,[5503, 3061, 991, 127, 73, 23],5503,4) :=
    Profile267Arm991.of_check (st := (172260993648473003822143242240,107575418076803615553060727765,[5503, 3061, 991, 127, 73, 23],5503,4)) (frontier := boundary) boundaryCover certificate
  obtain rfl := List.mem_singleton.mp member
  exact root p prime high mod3 far T allowed balance inv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.H2 := combine (by
  unfold checked boundary
  decide +kernel)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
