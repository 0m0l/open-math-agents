import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1

/-!
Separate the absolute prime-count bounds by the size of their inputs. The
three smaller counts and two larger counts can be checked independently.
Credit: @tharunekam. The bounds were introduced in upstream PR #25375.
-/

namespace OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1

def H1 : Prop := Nat.primeCounting 28006150079 ≤ 1217243859

def H2 : Prop :=
  8190661670 ≤ Nat.primeCounting 204778727327 ∧
    21351698637 ≤ Nat.primeCounting 555157672301

def H3 : Prop :=
  382482495195 ≤ Nat.primeCounting 11092009835083 ∧
    Nat.primeCounting 11092009835083 ≤ 382482495196

def H4 : Prop := Nat.primeCounting 30110134441897 ≤ 1003670521508

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.H4 := by
  intro h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂.1, h₂.2, h₃, h₄⟩

end OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1
