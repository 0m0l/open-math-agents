import OMAStatements.S_oeis_a152929

open OMA.S_oeis_a152929 in
private theorem f : type_of% @main
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | n+3, _ => by
    have h := f (n+1) (by omega)
    have j := f (n+2) (by omega)
    simp only [a, lucas, Nat.fib_add_two, Nat.cast_add] at *
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a152929.main := f
