import Mathlib.Algebra.ContinuedFractions.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.LiminfLimsup

def FreemanFibonacciDensity.standardWords : ℕ → List Bool × List Bool
  | 0 => ([true], [true, false])
  | n + 1 =>
      let words := FreemanFibonacciDensity.standardWords n
      (words.2, words.2 ++ words.1)

def FreemanFibonacciDensity.fibonacciLetter (n : ℕ) : Bool :=
  let word := (FreemanFibonacciDensity.standardWords n).1
  (word[n]?).getD true

def FreemanFibonacciDensity.digits (m r s : ℕ) (n : ℕ) : ℕ :=
  let t := if FreemanFibonacciDensity.fibonacciLetter (n / 2) then r else s
  if n % 2 = 0 then t * m else t

def FreemanFibonacciDensity.finiteCF : List ℕ → ℚ
  | [] => 0
  | a :: tail =>
      (⟨(a : ℚ), Stream'.Seq.ofList (tail.map fun b => ⟨1, (b : ℚ)⟩)⟩ :
        GenContFract ℚ).convs' tail.length

def FreemanFibonacciDensity.IsFiniteMPalindrome (m : ℕ) (U : List ℕ) : Prop :=
  U ≠ [] ∧ (∀ a ∈ U, 0 < a) ∧
    FreemanFibonacciDensity.finiteCF U = (m : ℚ) * FreemanFibonacciDensity.finiteCF U.reverse

def FreemanFibonacciDensity.PrefixLength (m : ℕ) (A : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ FreemanFibonacciDensity.IsFiniteMPalindrome m (List.ofFn fun i : Fin n => A i)

noncomputable def FreemanFibonacciDensity.density (m : ℕ) (A : ℕ → ℕ) : ℝ :=
  let L := Nat.nth (FreemanFibonacciDensity.PrefixLength m A)
  Filter.limsup (fun k : ℕ => (L k : ℝ) / (L (k + 1) : ℝ)) Filter.atTop

def wishpool_target_prop : Prop :=
  ∀ m r s : ℕ, 0 < m → 0 < r → 0 < s → r ≠ s →
    let A := FreemanFibonacciDensity.digits m r s
    Set.Infinite {n : ℕ | FreemanFibonacciDensity.PrefixLength m A n} ∧
      FreemanFibonacciDensity.density m A = 1 / Real.goldenRatio
