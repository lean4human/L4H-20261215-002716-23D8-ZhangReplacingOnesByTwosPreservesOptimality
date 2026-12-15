# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zhang’s Question Five on replacing ones by twos in optimal expressions

## Original statement

    For a positive integer $\ell$ and a positive multiple $m$ of $\ell$, let $\lVert m\rVert_\ell$ be the least number of copies of $\ell$ needed to express $m$ using only addition, multiplication and parentheses.
    
    Let $n$ be any positive integer and let $R$ be any representation of $n$ by ones that uses exactly $\lVert n\rVert_1$ ones and satisfies the additive block restriction below. Let $a(n,R)$ be the positive even integer obtained by replacing every one in $R$ by a two, with the operations and parentheses kept in place.
    
    Does the equality
    $$
    \lVert a(n,R)\rVert_2=\lVert n\rVert_1
    $$
    hold for every such pair $(n,R)$? If the equality fails in general, what can be said about the pairs $(n,R)$ for which it holds or fails?

## Source or original work

    Pengcheng Zhang, The Two-Complexity of Even Positive Integers, Integers 24 (2024), article A109. Section Four, Further Questions, Question Five, printed and PDF page eleven.

## Definitions and assumptions

    In each additive block of $R$, flatten nested additions up to the next multiplication and count the summands that are literal ones. Each block has at most three such summands. Both minima in the question range over all expressions in their respective bases.
