// Each byte encodes 0 to 15 zeroes in its upper nibble, followed by
// one literal in its lower nibble. A low nibble of 15 escapes a full byte.
// The table's initial line is copied as written.
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    int c;
    do {
        c = getchar();
        if (c == EOF || putchar(c) == EOF) return EXIT_FAILURE;
    } while (c != '\n');
    while ((c = getchar()) != EOF) {
        for (int n = c >> 4; n > 0; --n) putchar(0);
        int value = c & 15;
        if (value == 15) value = getchar();
        if (value == EOF) return EXIT_FAILURE;
        putchar(value);
    }
    return (ferror(stdin) || fflush(stdout) || ferror(stdout)) ? EXIT_FAILURE : EXIT_SUCCESS;
}
