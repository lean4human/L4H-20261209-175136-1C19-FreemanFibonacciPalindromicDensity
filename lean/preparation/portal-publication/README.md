# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Freeman’s Conjecture 7.1 on the exact m-palindromic density of Fibonacci substitutions

## Original statement

    Let $F$ be the Fibonacci word, the limit of the nested words $S_0=a$, $S_1=ab$, $S_{n+2}=S_{n+1}S_n$, where juxtaposition denotes concatenation. For positive integers $m,r,s$ with $r\ne s$, write $A=F(m,r,s)$ for the digit sequence obtained by replacing $a$ by $(rm,r)$ and $b$ by $(sm,s)$.
    
    Write $L_0<L_1<\cdots$ for the lengths of all $m$-palindromic prefixes of $A$, in increasing order. Is it true that for every such triple
    $$
    d_m([A])=\limsup_{k\to\infty}\frac{L_k}{L_{k+1}}=\frac{1}{\varphi},
    \qquad \varphi=\frac{1+\sqrt{5}}{2}\,?
    $$

## Source or original work

    David M. Freeman, Generalized Palindromic Continued Fractions, arXiv:1604.06755v2 (25 January 2017). §7, Conjecture 7.1, second sentence beginning “Furthermore”, printed p. 10 and PDF p. 10.

## Definitions and assumptions

    For a nonempty finite list $U=(u_0,\dots,u_j)$ of positive integers, $[U]=[u_0;\,u_1,\dots,u_j]$ is its regular continued fraction value. The list qualifies as $m$-palindromic when $[U]=m[U^{\mathrm{rev}}]$, where $U^{\mathrm{rev}}$ denotes reversal. Each prefix length counts the initial digit. Freeman exhibits infinitely many qualifying lengths in §7. The ratios defining the density use consecutive lengths in the full enumeration, including prefixes that stop inside a substitution block if they qualify.
