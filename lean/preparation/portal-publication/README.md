# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Peter Bala’s coefficient integrality conjecture for OEIS A229049

## Original statement

    Prove that every coefficient of the formal power series
    
    $$\exp\!\left(\sum_{n=1}^{\infty}\frac{a(n)}{n}x^n\right)$$
    
    is an integer. The series is formed in $\mathbb{Q}[[x]]$, and the coefficient of $x^0$ is included.
    
    The question uses the formula printed in Bala’s note with the entry’s zero-based indexing. The example coefficients printed in the same note match the exponential with $a(n-1)$ through degree four.

## Source or original work

    Peter Bala proposed this in the FORMULA section of OEIS A229049 on January 13, 2016. The six-factor binomial sum is listed earlier in that section. The OEIS entry credits Paul D. Hanna as its author.

## Definitions and assumptions

    For each integer $n\geq 0$, define
    
    $$a(n)=\sum_{k=0}^{n}\prod_{j=0}^{5}\binom{n+jk}{k}.$$
    
    The sum starts at $k=0$ and includes $k=n$. In particular, $a(0)=1$ and $a(1)=721$.
