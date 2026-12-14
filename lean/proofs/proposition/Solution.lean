-- trureturing-ref: 875e645266e6ef2548e8d24b72fbe66d9dc88887
import Target
import D5.S1.Depth.ContinuedFractions.FreemanFibonacciDensity

open D5.S0.Tower.GoldenGapWord (fibWord)
open D5.S1.Words (fibWord_append_rec goldenWord index_lt_diagonal_level
  goldenWord_palindromic_prefix_iff)
open D5.S1.Depth.ContinuedFractions.FreemanFibonacciDensity (goldenDigit goldenDigit_density)
open D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation
  (encodeBlocks isFiniteMPalindrome_encodeBlocks_iff)

private theorem freeman_standardWords_eq (n : ℕ) :
    FreemanFibonacciDensity.standardWords n = (fibWord n, fibWord (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [FreemanFibonacciDensity.standardWords, ih, fibWord_append_rec n]

private theorem freeman_fibonacciLetter_eq (n : ℕ) :
    FreemanFibonacciDensity.fibonacciLetter n = goldenWord n := by
  simp only [FreemanFibonacciDensity.fibonacciLetter, freeman_standardWords_eq,
    getElem?_pos (fibWord n) n (index_lt_diagonal_level n), Option.getD_some, goldenWord]
  exact (List.get_eq_getElem (l := fibWord n) (i := ⟨n, index_lt_diagonal_level n⟩)).symm

private theorem freeman_digits_eq (m r s : ℕ) :
    FreemanFibonacciDensity.digits m r s = goldenDigit m r s := by
  funext n
  simp only [FreemanFibonacciDensity.digits, goldenDigit, freeman_fibonacciLetter_eq]
  split <;> simp [Nat.mul_comm]

private theorem freeman_finiteCF_eq (U : List ℕ) :
    FreemanFibonacciDensity.finiteCF U =
      D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation.finiteCF U := by
  cases U <;> rfl

private theorem freeman_prefixLength_eq (m : ℕ) (A : ℕ → ℕ) :
    FreemanFibonacciDensity.PrefixLength m A =
      D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation.PrefixLength m A := by
  funext n
  unfold FreemanFibonacciDensity.PrefixLength
    D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation.PrefixLength
    FreemanFibonacciDensity.IsFiniteMPalindrome
    D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation.IsFiniteMPalindrome
  simp only [freeman_finiteCF_eq]

private theorem freeman_density_eq (m : ℕ) (A : ℕ → ℕ) :
    FreemanFibonacciDensity.density m A =
      D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation.density m A := by
  unfold FreemanFibonacciDensity.density
    D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation.density
  rw [freeman_prefixLength_eq]

-- Adapted from the pinned Trureturing block regrouping proof (Apache-2.0).
private theorem freeman_even_prefix (m r s n : ℕ) :
    (List.ofFn fun i : Fin (2 * n) => goldenDigit m r s i) =
      encodeBlocks m ((List.ofFn fun i : Fin n => goldenWord i).map
        fun b => if b then r else s) := by
  rw [List.ofFn_mul', encodeBlocks, List.flatMap_def, List.map_map, List.map_ofFn]
  refine congrArg (fun blocks : Fin n → List ℕ => (List.ofFn blocks).flatten) ?_
  funext i
  simp only [List.ofFn_succ, List.ofFn_zero]
  let t := if goldenWord i then r else s
  change [goldenDigit m r s (2 * (i : ℕ) + 0), goldenDigit m r s (2 * (i : ℕ) + 1)] =
    [m * t, t]
  have h0div : (2 * (i : ℕ) + 0) / 2 = i := by omega
  have h1div : (2 * (i : ℕ) + 1) / 2 = i := by omega
  have h0mod : (2 * (i : ℕ) + 0) % 2 = 0 := by omega
  have h1mod : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
  simp only [goldenDigit, h0div, h1div, h0mod, h1mod,
    ite_true, ite_eq_right Nat.one_ne_zero, t]

private theorem freeman_fib_lower (j : ℕ) : 3 ≤ Nat.fib (j + 4) :=
  (show 3 ≤ Nat.fib 4 by decide).trans (Nat.fib_mono (by omega))

private theorem freeman_even_qualifies {m r s : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) (j : ℕ) :
    D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation.PrefixLength
      m (goldenDigit m r s) (2 * (Nat.fib (j + 4) - 2)) := by
  let n := Nat.fib (j + 4) - 2
  have hFib := freeman_fib_lower j
  have hn : 0 < n := by
    dsimp [n]
    omega
  refine ⟨Nat.mul_pos (by decide) hn, ?_⟩
  rw [freeman_even_prefix]
  let letters := List.ofFn fun i : Fin n => goldenWord i
  let digit : Bool → ℕ := fun b => if b then r else s
  have hNonempty : letters.map digit ≠ [] := by
    intro h
    exact (Nat.ne_of_gt hn) (by simpa [letters] using congrArg List.length h)
  have hDigits : ∀ t ∈ letters.map digit, 0 < t := by
    intro t ht
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht
    cases b with
    | false => simpa [digit] using hs
    | true => simpa [digit] using hr
  have hLetters : List.Palindrome letters :=
    (goldenWord_palindromic_prefix_iff n).mpr ⟨j + 2, by omega, rfl⟩
  apply (isFiniteMPalindrome_encodeBlocks_iff hm hNonempty hDigits).mpr
  apply List.Palindrome.of_reverse_eq
  simpa only [List.map_reverse] using congrArg (List.map digit) hLetters.reverse_eq

private theorem freeman_qualifying_infinite {m r s : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) :
    Set.Infinite {n : ℕ |
      D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation.PrefixLength
        m (goldenDigit m r s) n} := by
  let lengths : ℕ → ℕ := fun j => 2 * (Nat.fib (j + 4) - 2)
  have hMono : StrictMono lengths := by
    intro i j hij
    have hFib : Nat.fib (i + 4) < Nat.fib (j + 4) :=
      (Nat.fib_lt_fib (m := i + 4) (by omega)).2 (by omega)
    have hi := freeman_fib_lower i
    dsimp [lengths]
    omega
  exact Set.infinite_of_injective_forall_mem hMono.injective
    (fun j => freeman_even_qualifies hm hr hs j)

theorem wishpool_solution : wishpool_target_prop := by
  intro m r s hm hr hs hrs
  change Set.Infinite {n : ℕ | FreemanFibonacciDensity.PrefixLength m
      (FreemanFibonacciDensity.digits m r s) n} ∧
    FreemanFibonacciDensity.density m (FreemanFibonacciDensity.digits m r s) =
      1 / Real.goldenRatio
  rw [freeman_digits_eq m r s, freeman_density_eq m (goldenDigit m r s),
    freeman_prefixLength_eq m (goldenDigit m r s)]
  exact ⟨freeman_qualifying_infinite hm hr hs, goldenDigit_density hm hr hs hrs⟩
