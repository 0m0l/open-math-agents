import Mathlib

namespace OMA.S_mo_326493

open Finset

/- 两层受限圈积 C₂ ≀ (C₂ ≀ ℤ)。每层用亮灯位置的有限集和当前游标表示。 -/
abbrev BasePt := Finset ℤ × ℤ
abbrev Lamp := Finset BasePt × BasePt

def Near (x y : BasePt) (n : ℕ) : Prop :=
  |x.2 - y.2| ≤ (n : ℤ) ∧ ∀ i : ℤ, (i ∈ x.1 ↔ i ∈ y.1) ∨ |x.2 - i| ≤ (n : ℤ)

/- 从单点出发逐条接边，可以加入辅助顶点。每条边的费用为 n+1。
   Near x y n 表示两游标及所有内层差异灯位都在以 x 的游标为中心、
   半径为 n 的区间内。 -/
inductive TreeCost : Finset BasePt → ℕ → Prop
  | root (x : BasePt) : TreeCost {x} 0
  | add {s : Finset BasePt} {m n : ℕ} {x y : BasePt} :
      TreeCost s m → x ∈ s → Near x y n → TreeCost (insert y s) (m+n+1)

def sites (x y : Lamp) : Finset BasePt :=
  insert x.2 (insert y.2 ((x.1 \ y.1) ∪ (y.1 \ x.1)))

def Covers (s : Finset BasePt) (n : ℕ) : Prop :=
  ∃ t, s ⊆ t ∧ TreeCost t n

noncomputable def cost (s : Finset BasePt) : ℕ := sInf {n | Covers s n}

/- 与标准字距离 d 的比较（生成元为左右移动、切内灯、切外灯）。
   沿字路径依次接边，每个基群步满足 Near 1，差异外灯均须切换，故 D ≤ 2d。
   反过来，每条 Near n 边可先走到区间左端，扫到右端，再走到目标游标，
   至多移动 5n 次、切内灯 2n+1 次。反向可沿原路逆行。将连接树从起点
   往返遍历，再走到终点，每条边至多经过三次，首次到访时切换所需外灯，
   故 d ≤ 21D。代入下述两个不等式只改变常数 C。
   最小费用存在性由证明文件中的 cover_exists 给出。 -/
noncomputable def D (x y : Lamp) := cost (sites x y) + ((x.1 \ y.1) ∪ (y.1 \ x.1)).card

/- 非等变 Hilbert 压缩。取所有正可行指数的上确界，不要求端点可达。 -/
def Good (a : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : CompleteSpace H) (f : Lamp → H) (C : ℝ), 0 < C ∧
    ∀ x y : Lamp, (D x y : ℝ) ^ a ≤ C * ‖f x - f y‖ ∧
      ‖f x - f y‖ ≤ C * (D x y : ℝ)

theorem main : IsLUB {a : ℝ | 0 < a ∧ Good a} (1/2) := by sorry

end OMA.S_mo_326493
